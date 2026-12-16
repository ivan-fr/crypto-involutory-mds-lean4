/*
 * Independent Zero-Dependency Strict C99 Verifier (Verifier 2 of 3)
 * for Low-Latency Involutory MDS Diffusion Circuits.
 *
 * Build & Run:
 *   cc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_circuits.c -o /tmp/verify_circuits
 *   /tmp/verify_circuits data
 *
 * Zero floating-point operations. Independently checks:
 *   - Exact gate counts, exact depths, DAG / strict in-place s-XOR validity
 *   - Direct gate-level circuit execution on all basis vectors e_0 .. e_{N-1}
 *   - Direct C(C(e_k)) = e_k and linearity/involutivity on 10,000 pseudorandom vectors
 *   - Exact M^2 = I_N over GF(2)
 *   - Exact GF(2) rank of all 69/69 square block submatrices (16 1x1, 36 2x2, 16 3x3, 1 4x4)
 *   - Exhaustive branch number = 5 over all 65,535 nonzero vectors for 16x16 circuits
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_GATES 256
#define MAX_WIRES 320
#define MAX_N 32

typedef struct {
    const char *fname;
    int is_sxor;
    int N;
    int expected_gates;
    int expected_depth;
} CircuitSpec;

static const CircuitSpec SPECS[6] = {
    { "inv32_gxor_73_depth4.txt", 0, 32, 73, 4 },
    { "inv32_gxor_69_depth5.txt", 0, 32, 69, 5 },
    { "inv32_sxor_68_depth6.txt", 1, 32, 68, 6 },
    { "inv32_gxor_87_depth3.txt", 0, 32, 87, 3 },
    { "inv16_gxor_38_depth4.txt", 0, 16, 38, 4 },
    { "inv16_gxor_37_depth5.txt", 0, 16, 37, 5 },
};

static int gf2_rank(const uint32_t *rows, int nrows) {
    uint32_t basis[MAX_N];
    uint32_t pivs[MAX_N];
    int rank = 0;
    for (int i = 0; i < nrows; ++i) {
        uint32_t x = rows[i];
        for (int j = 0; j < rank; ++j) {
            if (x & pivs[j]) {
                x ^= basis[j];
            }
        }
        if (x != 0u) {
            basis[rank] = x;
            pivs[rank] = x & (0u - x);
            ++rank;
        }
    }
    return rank;
}

static int verify_all_69_minors(const uint32_t *M, int N) {
    int w = N / 4;
    uint32_t mask = (1u << w) - 1u;
    int checked = 0;
    uint32_t sub[MAX_N];

    /* 16 submatrices of size 1x1 */
    for (int rb = 0; rb < 4; ++rb) {
        for (int cb = 0; cb < 4; ++cb) {
            for (int i = 0; i < w; ++i) {
                sub[i] = (M[rb * w + i] >> (cb * w)) & mask;
            }
            if (gf2_rank(sub, w) != w) return -1;
            ++checked;
        }
    }

    /* 36 submatrices of size 2x2 */
    for (int r0 = 0; r0 < 4; ++r0) {
        for (int r1 = r0 + 1; r1 < 4; ++r1) {
            for (int c0 = 0; c0 < 4; ++c0) {
                for (int c1 = c0 + 1; c1 < 4; ++c1) {
                    int idx = 0;
                    int rbs[2] = { r0, r1 };
                    for (int b = 0; b < 2; ++b) {
                        for (int i = 0; i < w; ++i) {
                            uint32_t row = M[rbs[b] * w + i];
                            uint32_t lo = (row >> (c0 * w)) & mask;
                            uint32_t hi = (row >> (c1 * w)) & mask;
                            sub[idx++] = lo | (hi << w);
                        }
                    }
                    if (gf2_rank(sub, 2 * w) != 2 * w) return -2;
                    ++checked;
                }
            }
        }
    }

    /* 16 submatrices of size 3x3 */
    for (int r0 = 0; r0 < 4; ++r0) {
        for (int r1 = r0 + 1; r1 < 4; ++r1) {
            for (int r2 = r1 + 1; r2 < 4; ++r2) {
                for (int c0 = 0; c0 < 4; ++c0) {
                    for (int c1 = c0 + 1; c1 < 4; ++c1) {
                        for (int c2 = c1 + 1; c2 < 4; ++c2) {
                            int idx = 0;
                            int rbs[3] = { r0, r1, r2 };
                            for (int b = 0; b < 3; ++b) {
                                for (int i = 0; i < w; ++i) {
                                    uint32_t row = M[rbs[b] * w + i];
                                    uint32_t p0 = (row >> (c0 * w)) & mask;
                                    uint32_t p1 = (row >> (c1 * w)) & mask;
                                    uint32_t p2 = (row >> (c2 * w)) & mask;
                                    sub[idx++] = p0 | (p1 << w) | (p2 << (2 * w));
                                }
                            }
                            if (gf2_rank(sub, 3 * w) != 3 * w) return -3;
                            ++checked;
                        }
                    }
                }
            }
        }
    }

    /* 1 full 4x4 matrix */
    if (gf2_rank(M, N) != N) return -4;
    ++checked;
    return checked;
}

static uint32_t eval_gxor(int N, int ngates, const int *ga, const int *gb,
                          const int *outs, uint32_t x) {
    uint8_t w[MAX_WIRES];
    for (int i = 0; i < N; ++i) {
        w[i] = (uint8_t)((x >> i) & 1u);
    }
    for (int k = 0; k < ngates; ++k) {
        w[N + k] = (uint8_t)(w[ga[k]] ^ w[gb[k]]);
    }
    uint32_t y = 0u;
    for (int i = 0; i < N; ++i) {
        if (w[outs[i]]) y |= (1u << i);
    }
    return y;
}

static uint32_t eval_sxor(int N, int ngates, const int *gd, const int *gs,
                          const int *perm, uint32_t x) {
    uint8_t reg[MAX_N];
    for (int i = 0; i < N; ++i) {
        reg[i] = (uint8_t)((x >> i) & 1u);
    }
    for (int k = 0; k < ngates; ++k) {
        reg[gd[k]] ^= reg[gs[k]];
    }
    uint32_t y = 0u;
    for (int i = 0; i < N; ++i) {
        if (reg[perm[i]]) y |= (1u << i);
    }
    return y;
}

static uint32_t mat_vec_mul(const uint32_t *M, uint32_t x, int N) {
    uint32_t y = 0u;
    for (int r = 0; r < N; ++r) {
        uint32_t v = M[r] & x;
        uint32_t p = 0u;
        while (v) {
            p ^= (v & 1u);
            v >>= 1;
        }
        if (p) y |= (1u << r);
    }
    return y;
}

static int nibble_weight(uint32_t v) {
    return ((v & 0x000Fu) != 0u) + ((v & 0x00F0u) != 0u)
         + ((v & 0x0F00u) != 0u) + ((v & 0xF000u) != 0u);
}

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static int audit_one(const char *data_dir, const CircuitSpec *sp) {
    char path[1024];
    int nprinted = snprintf(path, sizeof(path), "%s/%s", data_dir, sp->fname);
    if (nprinted < 0 || (size_t)nprinted >= sizeof(path)) {
        fprintf(stderr, "Path too long\n");
        return 1;
    }

    FILE *fp = fopen(path, "r");
    if (!fp) {
        fprintf(stderr, "Failed to open %s\n", path);
        return 1;
    }

    int ga[MAX_GATES], gb[MAX_GATES], outs[MAX_N], perm[MAX_N];
    uint32_t file_rows[MAX_N];
    int ngates = 0, nrows = 0, has_outs = 0, has_perm = 0;
    char line[1024];

    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        if (strncmp(line, "GATE ", 5) == 0) {
            int widx = -1, a = -1, b = -1;
            if (sscanf(line, "GATE %d = %d ^ %d", &widx, &a, &b) != 3) {
                fclose(fp); return 2;
            }
            if (widx != sp->N + ngates || a < 0 || a >= widx || b < 0 || b >= widx || a == b) {
                fclose(fp); return 3;
            }
            if (ngates >= MAX_GATES) { fclose(fp); return 4; }
            ga[ngates] = a;
            gb[ngates] = b;
            ++ngates;
        } else if (strncmp(line, "XOR ", 4) == 0) {
            int d = -1, s = -1;
            if (sscanf(line, "XOR %d %d", &d, &s) != 2) {
                fclose(fp); return 5;
            }
            if (d < 0 || d >= sp->N || s < 0 || s >= sp->N || d == s) {
                fclose(fp); return 6;
            }
            if (ngates >= MAX_GATES) { fclose(fp); return 7; }
            ga[ngates] = d;
            gb[ngates] = s;
            ++ngates;
        } else if (strncmp(line, "OUTS ", 5) == 0) {
            char *p = line + 5;
            for (int i = 0; i < sp->N; ++i) {
                char *endp = NULL;
                long v = strtol(p, &endp, 10);
                if (endp == p) { fclose(fp); return 8; }
                outs[i] = (int)v;
                p = endp;
            }
            has_outs = 1;
        } else if (strncmp(line, "PERM ", 5) == 0) {
            char *p = line + 5;
            for (int i = 0; i < sp->N; ++i) {
                char *endp = NULL;
                long v = strtol(p, &endp, 10);
                if (endp == p) { fclose(fp); return 9; }
                perm[i] = (int)v;
                p = endp;
            }
            has_perm = 1;
        } else if (strncmp(line, "ROW ", 4) == 0) {
            int ridx = -1;
            unsigned int val = 0u;
            if (sscanf(line, "ROW %d %x", &ridx, &val) != 2 || ridx != nrows || nrows >= sp->N) {
                fclose(fp); return 10;
            }
            file_rows[nrows++] = (uint32_t)val;
        }
    }
    fclose(fp);

    if (ngates != sp->expected_gates || nrows != sp->N) return 11;

    int depth = 0;
    if (sp->is_sxor) {
        if (!has_perm) return 12;
        uint8_t seen[MAX_N];
        memset(seen, 0, sizeof(seen));
        for (int i = 0; i < sp->N; ++i) {
            if (perm[i] < 0 || perm[i] >= sp->N || seen[perm[i]]) return 13;
            seen[perm[i]] = 1;
        }
        int dp[MAX_N];
        for (int i = 0; i < sp->N; ++i) dp[i] = 0;
        for (int k = 0; k < ngates; ++k) {
            int da = dp[ga[k]];
            int db = dp[gb[k]];
            dp[ga[k]] = (da > db ? da : db) + 1;
        }
        for (int i = 0; i < sp->N; ++i) {
            if (dp[i] > depth) depth = dp[i];
        }
    } else {
        if (!has_outs) return 14;
        for (int i = 0; i < sp->N; ++i) {
            if (outs[i] < 0 || outs[i] >= sp->N + ngates) return 15;
        }
        int dp[MAX_WIRES];
        for (int i = 0; i < sp->N; ++i) dp[i] = 0;
        for (int k = 0; k < ngates; ++k) {
            int da = dp[ga[k]];
            int db = dp[gb[k]];
            dp[sp->N + k] = (da > db ? da : db) + 1;
        }
        for (int i = 0; i < sp->N; ++i) {
            if (dp[outs[i]] > depth) depth = dp[outs[i]];
        }
    }
    if (depth != sp->expected_depth) return 16;

    /* Evaluate on all N basis vectors and check C(C(e_k)) == e_k */
    uint32_t M_eval[MAX_N];
    memset(M_eval, 0, sizeof(M_eval));
    for (int k = 0; k < sp->N; ++k) {
        uint32_t ek = 1u << k;
        uint32_t yk = sp->is_sxor
            ? eval_sxor(sp->N, ngates, ga, gb, perm, ek)
            : eval_gxor(sp->N, ngates, ga, gb, outs, ek);
        uint32_t zk = sp->is_sxor
            ? eval_sxor(sp->N, ngates, ga, gb, perm, yk)
            : eval_gxor(sp->N, ngates, ga, gb, outs, yk);
        if (zk != ek) return 17;
        for (int r = 0; r < sp->N; ++r) {
            if ((yk >> r) & 1u) M_eval[r] |= (1u << k);
        }
    }

    for (int r = 0; r < sp->N; ++r) {
        if (M_eval[r] != file_rows[r]) return 18;
    }

    /* Check M^2 == I_N */
    for (int r = 0; r < sp->N; ++r) {
        uint32_t acc = 0u;
        for (int k = 0; k < sp->N; ++k) {
            if ((M_eval[r] >> k) & 1u) acc ^= M_eval[k];
        }
        if (acc != (1u << r)) return 19;
    }

    /* Check linearity & involutivity on 10,000 pseudorandom vector pairs */
    uint64_t rng = 0x243F6A8885A308D3ULL ^ (uint64_t)(sp->N * 1000 + ngates);
    uint32_t vmask = (sp->N == 32) ? 0xFFFFFFFFu : ((1u << sp->N) - 1u);
    for (int t = 0; t < 10000; ++t) {
        uint32_t x = (uint32_t)(xorshift64(&rng)) & vmask;
        uint32_t y = (uint32_t)(xorshift64(&rng)) & vmask;
        uint32_t cx = sp->is_sxor
            ? eval_sxor(sp->N, ngates, ga, gb, perm, x)
            : eval_gxor(sp->N, ngates, ga, gb, outs, x);
        uint32_t cy = sp->is_sxor
            ? eval_sxor(sp->N, ngates, ga, gb, perm, y)
            : eval_gxor(sp->N, ngates, ga, gb, outs, y);
        uint32_t cxy = sp->is_sxor
            ? eval_sxor(sp->N, ngates, ga, gb, perm, x ^ y)
            : eval_gxor(sp->N, ngates, ga, gb, outs, x ^ y);
        uint32_t ccx = sp->is_sxor
            ? eval_sxor(sp->N, ngates, ga, gb, perm, cx)
            : eval_gxor(sp->N, ngates, ga, gb, outs, cx);
        if (cxy != (cx ^ cy) || ccx != x) return 20;
    }

    /* Verify all 69/69 block minors */
    int checked = verify_all_69_minors(M_eval, sp->N);
    if (checked != 69) return 21;

    /* Exhaustive branch number check for 16x16 */
    const char *extra = "";
    if (sp->N == 16) {
        int min_bn = 99;
        for (uint32_t x = 1u; x < 65536u; ++x) {
            uint32_t y = mat_vec_mul(M_eval, x, 16);
            int bn = nibble_weight(x) + nibble_weight(y);
            if (bn < min_bn) min_bn = bn;
        }
        if (min_bn != 5) return 22;
        extra = " | Exhaustive BN(65535)=5";
    }

    printf("[PASS] %-26s | N=%2d | %2d %-5s | depth=%d | M^2=I | 10k rand OK | %d/69 MDS%s\n",
           sp->fname, sp->N, ngates, sp->is_sxor ? "s-XOR" : "g-XOR", depth, checked, extra);
    return 0;
}

int main(int argc, char **argv) {
    const char *data_dir = (argc > 1) ? argv[1] : "data";
    printf("=== VERIFIER 2 (STRICT C99, ZERO-FLOAT) ===\n");
    for (int i = 0; i < 6; ++i) {
        int rc = audit_one(data_dir, &SPECS[i]);
        if (rc != 0) {
            fprintf(stderr, "[FAIL] %s failed with error code %d\n", SPECS[i].fname, rc);
            return 1;
        }
    }
    printf("ALL 6 CIRCUITS PASSED STRICT C99 INDEPENDENT VERIFICATION!\n");
    return 0;
}
