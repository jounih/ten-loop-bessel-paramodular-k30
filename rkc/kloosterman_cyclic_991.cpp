// Probe 991. Multiplicative cyclic convolution over a splitting prime.
#include <flint/nmod.h>
#include <flint/nmod_poly.h>
#include <flint/ulong_extras.h>
#include <cstdio>
#include <chrono>
#include <vector>
#include <stdexcept>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int p = std::stoi(argv[1]), degree = std::stoi(argv[2]);
    if (p < 7 || p > 499 || !n_is_prime(p) || (degree != 1 && degree != 2)) return 2;
    int q = degree == 1 ? p : p*p, order = q-1;
    int nonsquare = n_primitive_root_prime(p);
    // In F_p[s]/(s^2-nonsquare), find a full multiplicative orbit.
    std::vector<int> trace(order);
    for (int candidate = degree == 1 ? nonsquare : p; ; ++candidate) {
        if (candidate >= q) throw std::logic_error("missing generator");
        int u = candidate % p, v = candidate / p, x = 1, y = 0;
        int length = 0;
        do {
            trace[length++] = degree*x % p;
            int next = (x*u + y*v*nonsquare) % p;
            y = (x*v + y*u) % p;
            x = next;
        } while (x != 1 || y != 0);
        if (length == order) break;
    }

    auto hot = std::chrono::steady_clock::now();
    ulong r = ((1UL << 42) / p)*p+1;
    for (int residue = 0; residue < 2; ++residue) {
        do { r += p; } while (!n_is_prime(r));
        nmod_t mod;
        nmod_init(&mod, r);
        ulong root = 1;
        for (ulong t = 2; root == 1; ++t)
            root = nmod_pow_ui(t, (r-1)/p, mod);
        std::vector<ulong> phase(p, 1);
        for (int i = 1; i < p; ++i) phase[i] = nmod_mul(phase[i-1], root, mod);
        nmod_poly_t phases, square;
        nmod_poly_init2(phases, r, order);
        nmod_poly_init(square, r);
        for (int i = 0; i < order; ++i) nmod_poly_set_coeff_ui(phases, i, phase[trace[i]]);
        nmod_poly_mul(square, phases, phases);
        ulong total = 0;
        for (int i = 0; i < order; ++i) {
            ulong kl = nmod_add(nmod_poly_get_coeff_ui(square,i),
                                nmod_poly_get_coeff_ui(square,i+order),mod);
            ulong prev = 1, cur = kl;
            for (int k = 2; k <= 10; ++k) {
                ulong next = nmod_sub(nmod_mul(kl,cur,mod), nmod_mul(q,prev,mod),mod);
                prev = cur;
                cur = next;
            }
            total = nmod_add(total,cur,mod);
        }
        ulong negsum = nmod_neg(nmod_add(total,1,mod),mod);
        std::printf("%lu %lu\n",r,nmod_div(negsum,ulong(q)*q,mod));
        nmod_poly_clear(phases);
        nmod_poly_clear(square);
    }
    std::fprintf(stderr, "%.9f\n", std::chrono::duration<double>(
        std::chrono::steady_clock::now()-hot).count());
}
