"""Check the manuscript tables and fresh Lean kernels. Run with Python 3.10+."""

import argparse
import ast
import hashlib
import importlib.util
import json
import math
import os
import re
import shlex
import shutil
import subprocess
import tempfile
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE
MODULES = {
    1008: "AstraFourWallsCrack1008",
    1010: "AstraTameA6SigmaDelta1010",
    991: "AstraM10ParamodularSp4Cert991",
    964: "AstraK7DetAndK9Sp4964",
    1002: "AstraLPSExpanderAndM10Mod2Cert1002",
}


from observations import read

def check(condition, context):
    if not condition:
        raise ValueError(context)


def row(*cells):
    return " & ".join(map(str, cells)) + r" \\"


def eigenvalue(h, key):
    raw = ast.literal_eval(re.sub(r"(-?\d+/\d+)", r"'\1'", h["matrices"][key]))
    vector = h["right_eigenvector"]
    image = [sum(Fraction(x) * v for x, v in zip(r, vector)) for r in raw[3]]
    scale = image[0] / vector[0]
    check(scale.denominator == 1 and image[1] == scale * vector[1], key)
    return int(scale)


def tables():
    e, h, c, ref = (
        read(991, s) for s in ("euler", "hecke", "congruences", "omf5_reference")
    )
    old = read(964, "probe_964_results")
    q = read(989, "quartic")
    primes = [
        p for p in range(7, 500) if all(p % d for d in range(2, math.isqrt(p) + 1))
    ]
    data = {int(p): v for p, v in e["rows"].items()}
    check(sorted(data) == primes and len(primes) == 92, "prime coverage")
    for p, r in data.items():
        a, b, m = r["a"], r["b"], p**7
        check(
            r["P"] == [1, -a, b, -m * a, m * m] and a * a - 2 * b == r["trace_square"],
            p,
        )
        margins = [
            a * a - 4 * (b - 2 * m),
            16 * m - a * a,
            b + 2 * m,
            (b + 2 * m) ** 2 - 4 * m * a * a,
        ]
        check(margins == r["purity_margins"] and min(margins) >= 0, p)
        fields = old["arithmetic"]["rows"][str(p)]["fields"]
        for field in fields:
            d = field["d"]
            sums = [f["traces"]["10"] for f in fields[:d]]
            check(
                sum(v * t for v, t in zip(r["P"], reversed(sums))) + d * r["P"][d] == 0,
                (p, d),
            )
    check(
        h["published_trace_matches"] == 22 and h["published_middle_matches"] == 3,
        "orbit coverage",
    )
    check(
        len(h["genus_GG"]) == 3
        and h["dimensions"]
        == {str(d): 2 if d in (3, 5) else 0 for d in (1, 2, 3, 5, 6, 10, 15, 30)},
        "genus",
    )
    check(h["seed"] == "1,-1,1,0,0,1,-1,0,0,1,0,0,1,1,4", "Gram seed")
    check(
        h["conductor_block"] == 3
        and ref["omf5_commit"].startswith("f4d70561047c")
        and "1324322c4db9" in ref["url"],
        "orbit provenance",
    )
    check(
        round(e["benchmark"]["panel_s"], 1) == 13.8
        and e["benchmark"]["cpu"] == "Apple M1 Max",
        "benchmark",
    )
    check(
        [f["traces"]["10"] for f in old["arithmetic"]["rows"]["7"]["fields"]]
        == [-104, 1056868, -421254392, -2107404950972],
        "example at seven",
    )
    check(
        [data[p]["purity_margins"][0] for p in (7, 11, 13)]
        == [8691264, 172283904, 102115584],
        "Yoshida discriminants",
    )
    scan = q["scan"]
    check(
        len(scan) == 1368
        and (scan[0]["N"], scan[0]["k"], scan[0]["sign"], scan[0]["dyadic_linear"])
        == (30, 4, 1, -8),
        "dyadic scan",
    )
    check(
        [format(r["error"], ".2e") for r in scan[:2]] == ["2.33e-15", "4.09e-04"]
        and all(r["residual_bits"] == [-112, -112] for r in q["pari_checks"]),
        "scan precision",
    )
    check(
        len(c["first_disagreement"]) == 118
        and c["survivors"]["7"] == ["Harder weight8 30.3 plus Tate 2,5"],
        "Harder scan",
    )
    check(
        sum((n, k) == (30, 8) for n, k, _, _ in c["rational_newforms"]) == 6, "newforms"
    )
    (orbit,) = [f for f in ref["orbits"] if f["field_poly"] == [104, 1]]
    for p, a in zip(primes, orbit["trace_lambda_p"][3:]):
        check(a == data[p]["a"], ("published", p))
    for p, u in zip(primes, orbit["trace_lambda_p_square"][3:]):
        check(data[p]["b"] == p * (u + p**4 * (p * p + 1)), ("published middle", p))
    result = {
        "good": [],
        "bad": [],
        "moments": [],
        "harder": [],
        "period": [],
        "map": [],
    }
    check(sorted(map(int, h["good"])) == primes[:7], "Hecke coverage")
    for p in primes[:7]:
        a, u = (eigenvalue(h, op + str(p)) for op in ("p", "s"))
        b = p * (u + p**4 * (p * p + 1))
        check(
            [a, b] == [data[p]["a"], data[p]["b"]]
            and h["good"][str(p)] == dict(Tp=a, Tp2_neighbor=u, b=b),
            p,
        )
        result["good"].append(row(p, a, u, b))
    extra = read(1002, "hecke31")
    vector = h["right_eigenvector"]
    check(vector == [-245, 16], "primitive line")
    for key in ("Tp", "Tp2"):
        matrix = extra[key + "_matrix"]
        image = [
            sum(Fraction(x) * y for x, y in zip(r, vector, strict=True)) for r in matrix
        ]
        check(image == [extra[key] * y for y in vector], key)
    p, a, u = 31, extra["Tp"], extra["Tp2"]
    b = p * (u + p**4 * (p**2 + 1))
    check(b == extra["b"] and data[p]["P"] == [1, -a, b, -(p**7) * a, p**14], p)
    result["good"].append(row(p, a, u, b))
    extension = read(1006, "hecke")
    check(set(extension) == {"37", "41"}, "new Hecke primes")
    for p in primes[8:10]:
        record = extension[str(p)]
        a, u = (record[op]["eigenvalue"] for op in ("Tp", "Tp2"))
        for op, value in (("Tp", a), ("Tp2", u)):
            image = [
                sum(Fraction(x) * y for x, y in zip(r, vector, strict=True))
                for r in record[op]["matrix"]
            ]
            check(image == [value * y for y in vector], (p, op))
        b = p * (u + p**4 * (p * p + 1))
        check(record["P"] == data[p]["P"] == [1, -a, b, -(p**7) * a, p**14], p)
        result["good"].append(row(p, a, u, b))
    coefficients = data[233]["P"][::-1]
    translated = [
        sum(math.comb(i, j) * 4 ** (i - j) * coefficients[i] for i in range(j, 5)) % 49
        for j in range(5)
    ]
    check(translated == [35, 42, 7, 21, 1], "Eisenstein at seven")
    source = (ROOT / "lean" / (MODULES[1002] + ".lean")).read_text()
    literal = (
        source.split("def eulerPanel", 1)[1].split(":=", 1)[1].split("-- Binomial")[0]
    )
    check(
        ast.literal_eval(literal.strip()) == [(p, data[p]["P"]) for p in primes],
        "Lean Euler inputs",
    )
    residual = read(1002, "residual")["2"]["rows"]
    check(set(map(int, residual)) == set(primes), "mod-two coverage")
    for p in primes:
        check([x % 2 for x in data[p]["P"]] == [1, 0, 0, 0, 1], p)
        check(
            residual[str(p)]["factors"] == [[[1, 1], 4]]
            and residual[str(p)]["unit"] == 1,
            p,
        )
    census = read(1002, "fields")
    cubics = census["cubics"]
    counts = {g: sum(r["group"] == g for r in cubics) for g in ("C3", "S3")}
    check(
        counts == census["cubic_counts"] == {"C3": 1, "S3": 31} and len(cubics) == 32,
        "cubic census",
    )
    check({r["inert"] for r in cubics} == {7, 11, 13, 17, 19}, "witness coverage")
    for r in cubics:
        constant, b, a, lead = r["ascending"]
        p = r["inert"]
        check(
            lead == 1 and all((((x + a) * x + b) * x + constant) % p for x in range(p)),
            r,
        )
    for p, sign in orbit["atkin_lehner_eigenvals"]:
        v = eigenvalue(h, "p" + str(p))
        lam = (v + p * p) * (-1 if h["conductor_block"] % p == 0 else 1)
        s, t = sign * p**3, -(lam + sign * p**3)
        poly = [1, s + t, p**7 + s * t, s * p**7]
        check(h["bad"][str(p)] == dict(lambda_p=lam, eps=sign, P=poly), p)
        check(q["exceptional"][str(p)][:4] == poly, p)
        raw = e["raw_bad"][str(p)]
        check(raw == ([1, t, p**7, 0, 0] if p == 2 else poly + [0]), p)
        factor = f"$(1{s:+d}T)(1{t:+d}T+{p**7}T^2)$"
        result["bad"].append(row(p, v, sign, lam, factor))
    xs = [r["a"] / p**3.5 for p, r in data.items()]
    means = [sum(x**k for x in xs) / len(xs) for k in (1, 2, 4)]
    means.append(sum(r["b"] / p**7 for p, r in data.items()) / len(xs))
    haar = old["arithmetic"]["haar"]["USp4"]
    for label, value, stored, target in zip(
        ("$x$", "$x^2$", "$x^4$", "$y$"),
        means,
        e["moments"],
        [haar[0], haar[1], haar[3], 1],
    ):
        check(abs(value - stored) < 1e-14, label)
        result["moments"].append(row(label, f"{value:.4f}", target))
    (partner,) = [
        v for n, k, j, v in c["rational_newforms"] if (n, k, v[0]) == (30, 8, 512)
    ]
    check(len(partner) == 92 and partner[1] == 5460, "partner")
    tuples, entries, gcd = [], [], 0
    for p, f in zip(primes[1:], partner[1:]):
        a, b = data[p]["a"], data[p]["b"]
        u = p**2 + p**5
        diffs = [a - u - f, b - 2 * p**7 - u * f]
        check(all(d % 7 == 0 for d in diffs), p)
        gcd = math.gcd(gcd, *diffs)
        tuples.append((p, a, b, f))
        entries.append((p, f % 7, a % 7, b % 7))
    panel = read(1006, "census")
    check([r["p"] for r in panel] == primes[1:], "lift panel coverage")
    for rec, (p, a, b, f) in zip(panel, tuples, strict=True):
        u = f + p**2 + p**5
        v = 2 * p**7 + f * (p**2 + p**5)
        det = a * v - b * u
        check(
            rec
            == dict(
                p=p,
                delta_a=a - u,
                delta_b=b - v,
                minor=det,
                lift49=(a - u) % 49 == (b - v) % 49 == 0,
                minor49=det % 49 == 0,
            ),
            p,
        )
    check([r["p"] for r in panel if r["lift49"]] == [11, 127], "mod-49 lifts")
    check(gcd == 672 and len(entries) == 91, "congruence gcd")
    source = (ROOT / "lean" / (MODULES[991] + ".lean")).read_text()
    literal = (
        source.split("def harderData", 1)[1]
        .split(":= ", 1)[1]
        .split("def harderCheck")[0]
    )
    check(ast.literal_eval(literal.strip()) == tuples, "Lean input differs from counts")
    for i in range(31):
        cells = []
        for j in (i, i + 31, i + 62):
            cells.extend(entries[j] if j < len(entries) else ("",) * 4)
        result["harder"].append(row(*cells))
    periods = old["periods"]
    with localcontext() as ctx:
        ctx.prec = 70
        minor = Decimal(periods["minors"]["13"])
        check(
            str(minor).startswith("0.8372521760968391188739313714398861176153867167969")
            and periods["minors"]["12"].startswith("0.37154551858"),
            "printed minors",
        )
        check(
            Decimal(periods["max_grid_difference"]) < Decimal("3.38e-63"), "quadrature"
        )
        digits = periods["mellin_checks"][-1]["minor13_prediction"]
        check(
            len(os.path.commonprefix([str(minor), digits]).split(".")[1]) == 44,
            "shared digits",
        )
        for grid in periods["grids"].values():
            a, b = [list(map(Decimal, grid[i][:2])) for i in (1, 3)]
            check(abs(a[0] * b[1] - a[1] * b[0] - minor) < Decimal("1e-61"), "minor")
        for g in periods["mellin_checks"]:
            predicted = Decimal(g["minor13_prediction"])
            err = abs(predicted - minor)
            check(
                abs(err - Decimal(g["minor13_error"])) < Decimal("1e-63"),
                "period error",
            )
            coeff, exp = f"{err:.2E}".split("E")
            result["period"].append(
                row(
                    g["cutoff"],
                    f"{predicted:.38f}",
                    f"${coeff}\\times10^{{{int(exp)}}}$",
                )
            )
        control = read(989, "periods")["searches"]["control"]
        check(
            control["relation"] == [-14, 1]
            and abs(14 * err / Decimal(control["residual"]) - 1) < Decimal("1e-6"),
            "PSLQ",
        )
    scope = {
        "pairProduct": "Expansion of two reciprocal quadratics",
        "traceSquare": "Second power sum of a reciprocal pair of pairs",
        "yoshidaWitnesses": "No integral pair traces at 7, 11, 13",
        "skWitnesses": "Missing Tate root at 7, 11, 13",
        "cubeWitness": r"B\'ezout identity for the cube at 7",
        "harderPanel": "Length and divisibility of the 91-row list",
        "newtonFour": "Newton identities through degree four",
        "quarticReciprocity": "Reciprocal product over a commutative ring",
        "quadraticDiscriminant": "Discriminant bound for an integer pair trace",
        "pairBounds": "Endpoint inequalities over the rationals",
        "ninthAtTwo": "Integral monic factor obstruction for moment 9",
        "tenthAtSeven": "Integral monic factor obstruction for moment 10",
        "symCubeBezout": r"B\'ezout identity for the cube at 7",
        "countedWitnesses": "Newton identities and margins at two inputs",
    }
    for n, records in [(991, read(991, "audit")), (964, old["audit"])]:
        for rec in records:
            check(rec["kernel_equal"], rec["theorem"])
            name = rec["theorem"].split(".")[1]
            if name.startswith("operators"):
                prime = int(name.removeprefix("operators"))
                check(str(prime) in h["good"], name)
                meaning = f"Both matrix actions and spin conversion at {prime}"
            else:
                meaning = scope[name]
            result["map"].append(row(n, r"\texttt{" + name + "}", meaning))
    result["map"].append(
        row(
            1002,
            r"\texttt{modTwoPanel}",
            "Length and coefficient parity of the 92 quartics",
        )
    )
    return result


def replay():
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        env = {
            **os.environ,
            "ELAN_TOOLCHAIN": "leanprover/lean4:v4.36.0",
            "LEAN_PATH": tmp,
        }

        def run(args):
            run_result = subprocess.run(
                args, cwd=tmp, env=env, text=True, capture_output=True
            )
            output = run_result.stdout + run_result.stderr
            check(
                run_result.returncode == 0 and "warning:" not in output.lower(), output
            )
            return output

        check("version 4.36.0" in run(["lean", "--version"]), "toolchain")
        additional = [
            "AstraNextLevelEndgame1004",
            "AstraFermat5AndM10GlobalMod2Cert1004",
            "AstraFermat17PythagoreanAndM10Cert1006",
        ]
        for n, module in [*MODULES.items(), *((None, m) for m in additional)]:
            src = ROOT / "lean" / (module + ".lean")
            shutil.copy(src, tmp)
            run(["lean", "-DwarningAsError=true", "-o", module + ".olean", src.name])
            run(["leanchecker", "--fresh", module])
            if n is None:
                namespace = re.search(r"^namespace (\w+)", src.read_text(), re.M)[1]
                recs = [
                    {"theorem": namespace + "." + name}
                    for name in re.findall(r"^theorem (\w+)", src.read_text(), re.M)
                ]
                check(bool(recs), module)
            elif n in (1008, 1010):
                recs = (
                    read(1008, "formal")["audits"] if n == 1008 else read(1010, "audit")
                )
                declared = re.findall(r"^theorem (\w+)", src.read_text(), re.M)
                check(
                    {rec["theorem"] for rec in recs}
                    == {f"Astra{n}.{name}" for name in declared},
                    module,
                )
                check(all(rec["kernel_equal"] for rec in recs), module)
            elif n == 1002:
                theorem = "Astra1002.modTwoPanel"
                audit = {r["theorem"]: r for r in read(1002, "audit")}
                check(audit[theorem]["kernel_equal"], theorem)
                recs = [
                    {
                        "theorem": theorem,
                        "parsed_lean": "eulerPanel.length = 92 ∧ eulerPanel.all fourthPower = true",
                    }
                ]
            else:
                recs = (
                    read(991, "audit")
                    if n == 991
                    else read(964, "probe_964_results")["audit"]
                )
                check(
                    {r["theorem"] for r in recs}
                    == {
                        f"Astra{n}." + name
                        for name in re.findall(r"^theorem (\w+)", src.read_text(), re.M)
                    },
                    module,
                )
            names = {r["theorem"] for r in recs}
            lines = [
                "import " + module,
                "open " + (namespace if n is None else "Astra" + str(n)),
                "open Lean.Grind",
            ]
            for rec in recs:
                lines.extend(
                    [
                        *(
                            [
                                "example : "
                                + rec["parsed_lean"]
                                + " := "
                                + rec["theorem"]
                            ]
                            if "parsed_lean" in rec
                            else []
                        ),
                        "#print axioms " + rec["theorem"],
                    ]
                )
            Path(tmp, "Inspect.lean").write_text("\n".join(lines) + "\n")
            output = run(["lean", "-DwarningAsError=true", "Inspect.lean"])
            for name in names:
                match = re.search(
                    "'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", output
                )
                if match:
                    check(
                        set(match[1].split(", "))
                        <= {"propext", "Classical.choice", "Quot.sound"},
                        name,
                    )
                else:
                    check(f"'{name}' does not depend on any axioms" in output, output)
            print(
                f"{module}: fresh kernel, {len(names)} public declarations, no custom axioms"
            )


def replay_field_census(gp):
    program = (
        "for(a=0,3,for(b=0,5,for(c=0,2,D=2^a*3^b*5^c;"
        'for(i=1,2,V=nflist(["C3","S3"][i],D);for(j=1,#V,'
        "print([i,nfdisc(V[j]),Vecrev(Vec(V[j]))]))))))"
    )
    output = subprocess.run(
        [gp, "-fq"], input=program + "\n", text=True, capture_output=True, check=True
    )
    check(not output.stderr.strip(), output.stderr)
    fresh = Counter(
        (group, disc, tuple(coeffs))
        for group, disc, coeffs in map(json.loads, output.stdout.splitlines())
    )
    stored = Counter(
        ({"C3": 1, "S3": 2}[r["group"]], r["disc"], tuple(r["ascending"]))
        for r in read(1002, "fields")["cubics"]
    )
    check(fresh == stored, "PARI cubic enumeration")
    print("Fresh PARI enumeration matches all 32 archived defining polynomials.")


def field_tables(gp):
    def pari(program):
        ret = subprocess.run(
            [gp, "-fq", "-s", "96000000"],
            input=program + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        check(not ret.stderr.strip(), ret.stderr[:2000])
        return [json.loads(line) for line in ret.stdout.splitlines()]

    fields = read(1004, "fields")["rows"]
    arithmetic = read(1004, "arithmetic")
    counts = Counter()
    check(len({r[0] for r in fields}) == len(fields) == 17261, "catalogue labels")
    polynomial_checks = [
        "default(new_galois_format,1);",
        "test(c,p)={my(f=Polrev(c),g=polgalois(f),m);"
        "if(p,m=factormod(f,p,1));"
        "print([nfdisc(f),g[1],g[3],if(p,Vec(m[,1]),[]),if(p,vecmax(m[,2]),0)])};",
    ]
    for _, coeff, _, _, _, prime, _ in fields:
        polynomial_checks.append(f"test({coeff},{prime})")
    measured = read(991, "euler")["rows"]
    for record, actual in zip(fields, pari("\n".join(polynomial_checks)), strict=True):
        label, coeff, disc, group, order, p, degrees = record
        n, t = map(int, group.split("T"))
        check(len(coeff) == n + 1 and coeff[-1] == 1, label)
        check(actual == [disc, order, t, degrees, int(bool(p))], label)
        rest = abs(disc)
        for q in (2, 3, 5):
            while rest % q == 0:
                rest //= q
        check(rest == 1, label)
        check(bool(order & (order - 1)) == bool(p), label)
        if p:
            check(
                any(4 % d for d in degrees)
                and sum(degrees) == n
                and [c % 2 for c in measured[str(p)]["P"]] == [1, 0, 0, 0, 1],
                label,
            )
        counts[n, bool(p)] += 1
    check(
        max(r[5] for r in fields) == 79
        and sum(counts[n, True] for n in range(3, 7)) == 17026,
        "catalogue boundary",
    )
    historical = read(1004, "jones_roberts")
    for n in (5, 6):
        ref = historical[str(n)]
        raw = (HERE / "sources" / Path(ref["source"]).stem).read_bytes()
        check(hashlib.sha256(raw).hexdigest() == ref["sha256"], ref["source"])
        polys = raw.decode().replace(chr(92), "").strip()
        check(re.fullmatch(r"\[[0-9x +*^,\s-]+\]", polys), "historical input")
        selected = [
            c
            for _, c, _, g, *_ in fields
            if g.startswith(str(n) + "T")
            and (n == 5 or int(g.split("T")[1]) in (*range(1, 12), 13))
        ]
        program = (
            "A=" + "".join(polys.split()) + ";\nB=" + str(selected) + ";\n"
            "U=Set(apply(polredabs,A));V=Set(apply(c->polredabs(Polrev(c)),B));"
            "print([#A,#B,#U,#V,U==V])"
        )
        count = {5: 1506, 6: 3858}[n]
        check(pari(program) == [[count] * 4 + [1]], ("Jones--Roberts", n))
    basis = [-1, 2, 3, 5]
    quadratics = [
        math.prod(v for j, v in enumerate(basis) if mask >> j & 1)
        for mask in range(1, 16)
    ]
    discriminants = [d if d % 4 == 1 else 4 * d for d in quadratics]
    check(
        math.lcm(*map(abs, discriminants)) == 120
        and pari("print(bnrinit(bnfinit(x),[120,[1]],1,2).cyc)") == [[2] * 4],
        "ray layer",
    )
    signs = {}
    for p in sorted(map(int, measured)):
        key = tuple(1 if pow(d % p, (p - 1) // 2, p) == 1 else -1 for d in basis)
        signs.setdefault(key, p)
    check(
        len(signs) == 16
        and {" ".join(map(str, k)): v for k, v in signs.items()}
        == arithmetic["witnesses"],
        "Frobenius classes",
    )
    ray = [
        ("$" + "".join("+" if s == 1 else "-" for s in k) + "$", p)
        for k, p in signs.items()
    ]
    d5 = pari(
        "\n".join(
            f"b=bnfinit(x^2-({d}));print([{d},bnfcertify(b),bnrinit(b,25,1,5).cyc])"
            for d in quadratics
        )
    )
    check(
        d5 == arithmetic["d5"]["rows"]
        and all(ok and set(cyc) == {5} for _, ok, cyc in d5)
        and sum((5 ** (len(cyc) - 1) - 1) // 4 for _, _, cyc in d5) == 8,
        "dihedral count",
    )
    quartics = [r[1] for r in fields if r[3] == "4T1"]
    quartic_ray = pari(
        "print(bnrinit(bnfinit(x),[240,[1]],1,4).cyc)\n"
        f"V={quartics};print(#Set(apply(c->polredabs(Polrev(c)),V)))"
    )
    check(quartic_ray == [[4, 4, 2, 2], 24], "quartic bases")
    program = (
        "calc(c)={my(f=Polrev(c),b=bnfinit(f),r=bnrinit(b,750,1,5),g=galoisinit(f),"
        'm=bnrgaloismatrix(r,g)[1]);if(Vec(g.orders)!=[4],error("quartic"));'
        "print([c,bnfcertify(b),#r.cyc,vector(2,j,matsize(matkermod(m-(j+1)*matid(#m),5))[2])])};"
    )
    f20 = pari("\n".join([program, *(f"calc({c})" for c in quartics)]))
    check(
        f20 == arithmetic["f20"]["rows"]
        and all(ok for _, ok, _, _ in f20)
        and sum((5**d - 1) // 4 for _, _, _, dims in f20 for d in dims) == 82,
        "F20 count",
    )
    check(
        [sum(r[3] == g for r in fields) for g in ("5T2", "5T3", "6T15", "6T16")]
        == [8, 82, 574, 9497],
        "group counts",
    )
    return {
        "fields": [
            row(
                n, counts[n, False] + counts[n, True], counts[n, True], counts[n, False]
            )
            for n in range(3, 7)
        ],
        "ray": [row(*a, *b) for a, b in zip(ray[:8], ray[8:], strict=True)],
    }


def v4_tables(gp):
    from flint import nmod_poly

    census = read(1008, "census")
    moments = read(991, "euler")["rows"]
    images = []
    for ell in (11, 13, 17, 19, 23, 29):
        record = census[str(ell)]
        keys = (
            "irreducible",
            "simple_linear_nonzero_trace",
            "outside_order_1920",
            "outside_order_720",
        )
        primes = [record["witnesses"][key] for key in keys]
        for key, prime in zip(keys, primes):
            check(prime != ell, "unramified witness")
            data = moments[str(prime)]
            f = nmod_poly(data["P"][::-1], ell)
            factors = f.factor()[1]
            if key == "irreducible":
                ok = len(factors) == 1 and factors[0][0].degree() == 4
            elif key == "simple_linear_nonzero_trace":
                ok = data["a"] % ell and any(g.degree() == e == 1 for g, e in factors)
            else:
                h = int(key.rsplit("_", 1)[1])
                ok = (
                    all(e == 1 for _, e in factors)
                    and pow(nmod_poly([0, 1], ell), h, f).degree() > 0
                )
            check(ok, (ell, key, prime))
        index = math.gcd(7, ell - 1)
        check(index == record["multiplier_index"], ell)
        images.append(row(ell, *primes, index))

    # Use the original native traversal and maximal-order tests without
    # invoking the probe CLI, which writes its result archive.
    (source,) = (ROOT / "analysis").glob("1010_astra_tame*.py")
    spec = importlib.util.spec_from_file_location("probe1010", source)
    probe = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(probe)
    os.environ["GP"] = gp
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        previous = tempfile.tempdir
        tempfile.tempdir = tmp
        try:
            for name in ("hunter", "rank_box_search"):
                fresh = probe.hunter(rank_box=name == "rank_box_search")
                stored = read(1010, name)
                check(
                    {k: v for k, v in fresh.items() if k != "seconds"}
                    == {k: v for k, v in stored.items() if k != "seconds"},
                    name,
                )
                print(f"{name}: {fresh['discriminants_evaluated']:,} evaluations")
        finally:
            tempfile.tempdir = previous
    fields = read(1010, "hunter")["fields"]
    records = read(1010, "reconcile")["fields"]
    sextics = []
    for (c, disc, group), rec in zip(fields, records, strict=True):
        check(
            [c, disc, group] == [rec["canonical_polynomial"], rec["disc"], 16]
            and rec["group"] == "6T16",
            disc,
        )
        prime = rec["witness"]
        (degrees,) = probe.gp(
            f"print(vecsort(apply(z->z.f,idealprimedec(nfinit(Polrev({c})),{prime}))))"
        )
        check(prime == 7 and degrees == rec["degrees"] == [1, 5], disc)
        sextics.append(row(disc, "$(" + ",".join(map(str, c[:-1])) + ")$", "$(1,5)$"))
    tower = probe.tower()
    archived = read(1010, "tower")
    for key in (
        "relative_rank",
        "degree_K2",
        "class_group",
        "certified",
        "ray_cyclic",
        "places_at_2_3_5",
    ):
        check(tower[key] == archived[key], key)
    check(tower["relative_rank"] == 18 and tower["degree_K2"] == 4194304, "K2")
    for actual, stored in zip(tower["local"], archived["local"], strict=True):
        keys = ("q", "f_K1", "f_K2", "rank_after", "rank_loss")
        check(
            [actual[k] for k in keys]
            == [stored[k] for k in keys]
            == [stored["q"], 2, 4, 18, 0],
            stored["q"],
        )
    print(
        "Certified relative ray rank 18 and residue degree four at all ten Hecke primes."
    )
    return {"sextics": sextics, "images": images}


def recount_moments():
    flags = shlex.split(
        subprocess.check_output(
            ["pkg-config", "--cflags", "--libs", "flint"], text=True
        )
    )
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        exe = Path(tmp) / "cyclic"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-Werror",
                str(ROOT / "rkc/kloosterman_cyclic_991.cpp"),
                *flags,
                "-o",
                exe,
            ],
            cwd=tmp,
            env={**os.environ, "TMPDIR": tmp},
            check=True,
        )
        for prime, stored in read(991, "euler")["rows"].items():
            for d, expected in enumerate(
                (stored["a"], stored["trace_square"]), start=1
            ):
                proc = subprocess.run(
                    [exe, prime, str(d)], capture_output=True, text=True, check=True
                )
                (r, u), (s, v) = [
                    map(int, line.split()) for line in proc.stdout.splitlines()
                ]
                q = int(prime) ** d
                bound = (1 + 11 * (q - 1) * q**5) // q**2
                check(
                    r * s > 2 * bound and abs(expected) <= bound,
                    (prime, d, "CRT bound"),
                )
                check(
                    math.gcd(r, s) == 1 and expected % r == u and expected % s == v,
                    (prime, d, "moment residues"),
                )
    print("Recounted both extension degrees at all 92 good primes with FLINT.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--gp",
        metavar="EXECUTABLE",
        default=os.environ.get("GP", "gp"),
        help="PARI/GP executable (default: GP or gp)",
    )
    parser.add_argument(
        "--recount",
        action="store_true",
        help="rebuild the FLINT counter and repeat all 184 finite-field counts",
    )
    args = parser.parse_args()
    if args.recount:
        recount_moments()
    replay_field_census(args.gp)
    manuscript = (HERE / "main.tex").read_text()
    expected = tables()
    expected.update(field_tables(args.gp))
    expected.update(v4_tables(args.gp))
    headers = {
        "sextics": ["$d_K$", r"$(c_0,\ldots,c_5)$", "Degrees at 7"],
        "images": [r"$\ell$", "$X$", "$Y$", "$E_{1920}$", "$E_{720}$", "Index"],
        "fields": ["Degree", "Catalogued", "Excluded", "2-group"],
        "ray": ["Signs", "$p$", "Signs", "$p$"],
        "good": ["$p$", "$a_p=T(p)|_v$", "$u_p=T(p,2)|_v$", "$b_p$"],
        "bad": [
            "$p$",
            "$n_p$",
            r"$\epsilon_p$",
            r"$\lambda_p$",
            r"$P_p^{\rm spin}(F,T)$",
        ],
        "moments": ["Statistic", "Prime mean", r"$\mathrm{USp}(4)$ Haar mean"],
        "harder": ["$p$", "$h$", "$A$", "$B$"] * 3,
        "period": ["Cutoff", r"$\pi^2 L(M_7,3)/14$ (rounded)", "Absolute discrepancy"],
        "map": ["Probe", "Declaration", "Content of the declaration"],
    }
    bodies = re.findall(
        r"\\begin\{tabular\}.*?\\toprule(.*?)\\end\{tabular\}", manuscript, re.S
    )
    check(
        len(bodies) == len(expected) == manuscript.count(r"\begin{tabular}"),
        "table coverage",
    )
    seen = set()
    for body in bodies:
        head, content = body.split(r"\midrule")
        match = re.fullmatch(
            r"\s*% BEGIN (\w+)\n(.*?)\n% END \1\s*\\bottomrule\s*", content, re.S
        )
        check(match is not None, "unaccounted table cells")
        key, printed = match.groups()
        check(key not in seen and printed == "\n".join(expected[key]), key)
        check(head.strip().endswith(r"\\"), key)
        check(
            [cell.strip() for cell in head.strip()[:-2].split("&")] == headers[key], key
        )
        seen.add(key)
    replay()
    print(
        "All ten tables match. Ten Hecke pairs, three ramified factors, 92 purity tests, 91 mod-seven congruences, 92 mod-two quartics and all 17,026 catalogue exclusions. Verified the two mod-49 lifts and the Eisenstein witness at 233."
    )


if __name__ == "__main__":
    main()
