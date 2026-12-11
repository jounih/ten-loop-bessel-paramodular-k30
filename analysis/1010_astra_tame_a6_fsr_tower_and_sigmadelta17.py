"""Probe 1010. Replay individual parts or run all from the repository root."""

import argparse
import ctypes as ct
import importlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from time import perf_counter

from observations import read
import numpy as np
import sympy as sp
from flint import nmod_poly

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "analysis/results" / ("probe_" + Path(__file__).stem)
LEAN = ROOT / "lean/AstraTameA6SigmaDelta1010.lean"
SRC = ROOT / "rkc/fermat17_sigmadelta_neon_1010.c"
PREV = ROOT / "analysis/results/probe_1004_astra_fermat5_neon_and_m10_global_mod2"
PRIMES = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def save(name, data):
    OUT.mkdir(exist_ok=True)
    (OUT / (name + ".json")).write_text(json.dumps(data, indent=2) + "\n")


def gp(script):
    exe = os.getenv("GP") or shutil.which("gp") or "gp"
    result = subprocess.run(
        [exe, "-fq", "-s", "256M"],
        input=script,
        text=True,
        capture_output=True,
        check=True,
    )
    if result.stderr.strip():
        raise RuntimeError(result.stderr[:3000])
    return [json.loads(line) for line in result.stdout.splitlines()]


def tower():
    # The ray modulus 120 contains P^(2e+1) at every dyadic place.
    values = gp(f"""
f=x^2+1;for(i=1,3,f=polredbest(polcompositum(f,x^2-[2,3,5][i])[1]));
B=bnfinit(f,1);print([version(),Vecrev(Vec(f)),B.sign,B.cyc,bnfcertify(B)])
R=bnrinit(B,120,1,2);print(R.cyc)
S=concat(apply(p->idealprimedec(B,p),[2,3,5]));U=bnfunits(B,S)[1];
print(vector(3,i,apply(z->[z.e,z.f],idealprimedec(B,[2,3,5][i]))))
print(vector(#U,j,vector(matsize(U[j])[1],k,[Vec(nfalgtobasis(B,U[j][k,1])),U[j][k,2]])))
print(vector(16,j,apply(t->[numerator(t),denominator(t)],Vecrev(Vec(B.zk[j])))))
for(i=1,10,q={PRIMES}[i];print([q,apply(z->[z.f,Vec(bnrisprincipal(R,z,0))],idealprimedec(B,q))]))
""")
    (version, poly, signature, cl, cert), ray, bad_places, units, basis, *local = values
    assert cert == 1 and ray == [2] * len(units) and len(poly) == 17
    prime_rows = []
    for q, places in local:
        degrees = {f for f, _ in places}
        lifts = {f * (2 if any(coords) else 1) for f, coords in places}
        assert len(degrees) == len(lifts) == 1 and max(degrees) <= 2 and max(lifts) <= 4
        prime_rows.append(
            dict(
                q=q,
                f_K1=degrees.pop(),
                f_K2=lifts.pop(),
                primes_above=len(places),
                rank_after=len(ray),
                rank_loss=0,
                ray_frobenius=places[0][1],
            )
        )
    assert [r["q"] for r in prime_rows] == PRIMES

    def signs(q):
        return " ".join(str(sp.kronecker_symbol(d, q)) for d in (-1, 2, 3, 5))

    present = {signs(q) for q in PRIMES}
    first = read(1004, "arithmetic")["witnesses"]
    missing = {v: q for v, q in first.items() if v not in present and v != "1 1 1 1"}
    assert all(signs(q) == v for v, q in first.items())
    return dict(
        missing_nonidentity_K1_classes_and_witness_primes=missing,
        distinct_panel_K1_classes=len(present),
        gp=version,
        polynomial_low_first=poly,
        signature=signature,
        class_group=cl,
        certified=True,
        ray_modulus=120,
        ray_cyclic=ray,
        places_at_2_3_5=bad_places,
        quadratic_extensions_over_K1=2 ** len(ray) - 1,
        biquadratic_extensions_over_K1=((2 ** len(ray) - 1) * (2 ** len(ray) - 2)) // 6,
        integral_basis_power_coefficients=basis,
        factored_generators_basis_coordinates_and_exponents=units,
        local=prime_rows,
        relative_rank=len(ray),
        degree_K2=16 * 2 ** len(ray),
    )


def local_caps(p):
    # Within one irreducible residue factor of degree d and multiplicity m,
    # the local degrees sum to d*m, with f divisible by d. For each e,
    # count f/d copies of a part of size e. Serre's different bound is
    # e-1+e*v_p(e) per residue degree. At tame primes use only e coprime to p.
    cap = [0]
    for m in range(1, 7):
        cap.append(
            max(
                cap[m - e] + e - 1 + (e * ((e & -e).bit_length() - 1) if p == 2 else 0)
                for e in range(1, m + 1)
                if p == 2 or e % p
            )
        )
    result = []
    for digits in itertools.product(range(p), repeat=6):
        poly = nmod_poly([*digits[::-1], 1], p)
        result.append(sum(g.degree() * cap[m] for g, m in poly.factor()[1]))
    return result


def discriminant_header(path):
    # Generate integer-only Horner evaluation. Verify absolute monomial sum
    # fits signed 128 bits even before exploiting local conditions.
    x = sp.Symbol("x")
    args = sp.symbols("b c d e f g")
    delta = sp.discriminant(
        x**6 + sum(t * x**k for k, t in zip(range(5, -1, -1), args)), x
    )
    poly = sp.Poly(delta, *args)
    # T <= 61, a1<=3. Newton bounds used in the native enumerator.
    limits = [3, 37, 281, 2813, 1980, 1050]
    bound = sum(
        abs(c) * math.prod(a**i for a, i in zip(limits, powers))
        for powers, c in poly.terms()
    )
    assert bound < 2**126

    def emit(expr):
        if expr.is_Atom:
            return str(expr)
        if expr.is_Pow:
            return "(" + "*".join([emit(expr.base)] * int(expr.exp)) + ")"
        op = "+" if expr.is_Add else "*"
        return "(" + op.join(map(emit, expr.args)) + ")"

    in_last = sp.Poly(delta, args[4]).all_coeffs()
    assert len(in_last) == 7
    coefficients = [emit(sp.horner(v, *args[:4], args[5])) for v in in_last]
    path.write_text(
        "static std::array<I,7> prepare(I b,I c,I d,I e,I g){return {"
        + ",".join(coefficients)
        + "};}\n"
    )


def hunter(rank_box=False):
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        discriminant_header(tmp / "disc1010.inc")
        cmd = [
            "clang++",
            "-O3",
            "-std=c++17",
            "-I",
            tmp,
            ROOT / "analysis/hunter_sextic_1010.cpp",
            "-o",
            tmp / "hunter",
        ]
        subprocess.run(cmd, check=True)
        caps = "\n".join(" ".join(map(str, local_caps(p))) for p in (2, 3, 5))
        start = perf_counter()
        result = subprocess.run(
            [tmp / "hunter", *(["rank-box"] if rank_box else [])],
            input=caps,
            text=True,
            capture_output=True,
            check=True,
        )
        counts = list(map(int, result.stderr.split()))
        candidates = [json.loads(line) for line in result.stdout.splitlines()]
        assert len(candidates) == counts[1]
        program = """default(new_galois_format,1); seen=Map();
test(v)={
 my(f=Polrev(v[^1]),D=v[1]);
 if(!polisirreducible(f) || abs(nfdisc(f))!=D,return());
 my(g=polgalois(f)[3]);if(!setsearch([12,14,15,16],g),return());
 mapput(seen,polredabs(f),g)
};
"""
        program += "\n".join(f"test({v})" for v in candidates)
        program += (
            "\nforeach(Vec(seen),f,print([Vecrev(Vec(f)),nfdisc(f),mapget(seen,f)]))\n"
        )
        rows = gp(program)
        # Caps at 3,5 only gave necessary conditions on polynomial reductions.
        # Remove wild fields by testing in the maximal order.
        local = gp(
            "check(c)={my(B=nfinit(Polrev(c)));print(vector(2,i,apply(z->z.e,idealprimedec(B,[3,5][i]))))};\n"
            + "\n".join(f"check({r[0]})" for r in rows)
        )
        rows = [
            r
            for r, loc in zip(rows, local, strict=True)
            if all(e % p for p, es in zip((3, 5), loc) for e in es)
        ]
        return dict(
            targets=192 if rank_box else 360,
            discriminants_evaluated=counts[0],
            square_candidates=counts[1],
            seconds=perf_counter() - start,
            fields=[r for r in rows if r[2] >= 15],
            primitive_controls=rows,
            scope=f"primitive, tame at 3 and 5, v2<=11, v3,v5<={3 if rank_box else 5}, support 2,3,5",
        )


