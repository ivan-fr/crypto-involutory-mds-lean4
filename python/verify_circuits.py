#!/usr/bin/env python3
"""
Independent Zero-Dependency, Zero-Float Python Verifier (Verifier 1 of 3)
for Low-Latency Involutory MDS Diffusion Circuits.

Checks:
  1. SHA-256 integrity of all 6 circuit files against data/SHA256SUMS.txt.
  2. Exact gate count, exact circuit depth, and DAG / strict in-place s-XOR validity.
  3. Exact circuit execution on all N basis vectors e_0 .. e_{N-1}, direct C(C(e_k)) = e_k,
     matrix equality with ROW records, and M^2 = I_N over GF(2).
  4. Exact GF(2) rank of all 69/69 square block submatrices (16 1x1, 36 2x2, 16 3x3, 1 4x4).
  5. Exhaustive branch-number verification across all 65,535 nonzero inputs for 16x16 circuits.
  6. Bit-for-bit synchronization between data/*.txt and InvolutoryMDS/Cert*.lean.
"""

import hashlib
import itertools
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(ROOT, "data")
LEAN_DIR = os.path.join(ROOT, "InvolutoryMDS")

SPECS = [
    ("inv32_gxor_73_depth4.txt", "Cert32_d4_73.lean",      "gxor", 32, 73, 4),
    ("inv32_gxor_69_depth5.txt", "Cert32_d5_69.lean",      "gxor", 32, 69, 5),
    ("inv32_sxor_68_depth6.txt", "Cert32_d6_68_sxor.lean", "sxor", 32, 68, 6),
    ("inv32_gxor_87_depth3.txt", "Cert32_d3_87.lean",      "gxor", 32, 87, 3),
    ("inv16_gxor_38_depth4.txt", "Cert16_d4_38.lean",      "gxor", 16, 38, 4),
    ("inv16_gxor_37_depth5.txt", "Cert16_d5_37.lean",      "gxor", 16, 37, 5),
]


def verify_sha256_manifest():
    manifest_path = os.path.join(DATA_DIR, "SHA256SUMS.txt")
    with open(manifest_path, "r", encoding="utf-8") as f:
        entries = [line.strip().split() for line in f if line.strip()]
    assert len(entries) == len(SPECS), f"Expected {len(SPECS)} SHA256 entries, got {len(entries)}"
    seen = set()
    for expected_hash, fname in entries:
        fpath = os.path.join(DATA_DIR, fname)
        with open(fpath, "rb") as bf:
            actual_hash = hashlib.sha256(bf.read()).hexdigest()
        assert actual_hash == expected_hash, f"SHA-256 mismatch for {fname}: {actual_hash} != {expected_hash}"
        seen.add(fname)
    for fname, *_ in SPECS:
        assert fname in seen, f"Missing {fname} from SHA256SUMS.txt"
    print(f"[PASS] SHA-256 manifest verified ({len(entries)}/6 files exact match)")


def gf2_rank(rows):
    basis = []
    pivs = []
    for x in rows:
        for b, p in zip(basis, pivs):
            if x & p:
                x ^= b
        if x:
            basis.append(x)
            pivs.append(x & -x)
    return len(basis)


def verify_all_69_minors(M, N):
    w = N // 4
    mask = (1 << w) - 1
    checked = 0
    for rb in range(4):
        for cb in range(4):
            rows = [(M[rb * w + i] >> (cb * w)) & mask for i in range(w)]
            assert gf2_rank(rows) == w, f"1x1 singular block ({rb},{cb})"
            checked += 1
    for r0, r1 in itertools.combinations(range(4), 2):
        for c0, c1 in itertools.combinations(range(4), 2):
            rows = [
                ((M[rb * w + i] >> (c0 * w)) & mask) | (((M[rb * w + i] >> (c1 * w)) & mask) << w)
                for rb in (r0, r1)
                for i in range(w)
            ]
            assert gf2_rank(rows) == 2 * w, f"2x2 singular block ({r0},{r1})x({c0},{c1})"
            checked += 1
    for r0, r1, r2 in itertools.combinations(range(4), 3):
        for c0, c1, c2 in itertools.combinations(range(4), 3):
            rows = [
                ((M[rb * w + i] >> (c0 * w)) & mask)
                | (((M[rb * w + i] >> (c1 * w)) & mask) << w)
                | (((M[rb * w + i] >> (c2 * w)) & mask) << (2 * w))
                for rb in (r0, r1, r2)
                for i in range(w)
            ]
            assert gf2_rank(rows) == 3 * w, f"3x3 singular block ({r0},{r1},{r2})x({c0},{c1},{c2})"
            checked += 1
    assert gf2_rank(M) == N, "4x4 matrix singular"
    checked += 1
    assert checked == 69
    return checked


def mat_mul_gf2(A, B, N):
    out = [0] * N
    for i in range(N):
        r = A[i]
        acc = 0
        while r:
            lb = r & -r
            acc ^= B[lb.bit_length() - 1]
            r ^= lb
        out[i] = acc
    return out


def mat_vec_gf2(M, x, N):
    y = 0
    for r in range(N):
        if (M[r] & x).bit_count() & 1:
            y |= 1 << r
    return y


def nibble_weight(v):
    return (
        (1 if (v & 0x000F) else 0)
        + (1 if (v & 0x00F0) else 0)
        + (1 if (v & 0x0F00) else 0)
        + (1 if (v & 0xF000) else 0)
    )


def parse_data_file(path):
    gxor_gates = []
    sxor_gates = []
    outs = None
    perm = None
    rows = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            if s.startswith("GATE "):
                p = s.split()
                gxor_gates.append((int(p[1]), int(p[3]), int(p[5])))
            elif s.startswith("OUTS "):
                outs = [int(x) for x in s.split()[1:]]
            elif s.startswith("XOR "):
                p = s.split()
                sxor_gates.append((int(p[1]), int(p[2])))
            elif s.startswith("PERM "):
                perm = [int(x) for x in s.split()[1:]]
            elif s.startswith("ROW "):
                rows.append(int(s.split()[2], 16))
    return gxor_gates, sxor_gates, outs, perm, rows


def verify_lean_sync(fname, lean_name, kind, N, gxor_gates, sxor_gates, outs, perm, rows):
    lean_path = os.path.join(LEAN_DIR, lean_name)
    with open(lean_path, "r", encoding="utf-8") as f:
        src = f.read()

    # Extract gate pairs from `gates := [ ... ]`
    m_gates = re.search(r"gates\s*:=\s*\[(.*?)\]", src, re.S)
    assert m_gates is not None, f"Could not locate gates in {lean_name}"
    lean_gates = [(int(a), int(b)) for a, b in re.findall(r"⟨(\d+),\s*(\d+)⟩", m_gates.group(1))]

    if kind == "gxor":
        expected_pairs = [(a, b) for _, a, b in gxor_gates]
        assert lean_gates == expected_pairs, f"Gate mismatch between {fname} and {lean_name}"
        m_outs = re.search(r"outs\s*:=\s*\[(.*?)\]", src, re.S)
        assert m_outs is not None, f"Could not locate outs in {lean_name}"
        lean_outs = [int(x) for x in re.findall(r"\d+", m_outs.group(1))]
        assert lean_outs == outs, f"OUTS mismatch between {fname} and {lean_name}"
    else:
        assert lean_gates == sxor_gates, f"s-XOR gate mismatch between {fname} and {lean_name}"
        m_perm = re.search(r"perm\s*:=\s*\[(.*?)\]", src, re.S)
        assert m_perm is not None, f"Could not locate perm in {lean_name}"
        lean_perm = [int(x) for x in re.findall(r"\d+", m_perm.group(1))]
        assert lean_perm == perm, f"PERM mismatch between {fname} and {lean_name}"

    m_mat = re.search(r"def targetMatrix\s*:\s*List\s*\(BitVec\s*\d+\)\s*:=\s*\[(.*?)\]", src, re.S)
    assert m_mat is not None, f"Could not locate targetMatrix in {lean_name}"
    lean_rows = [int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]+)#\d+", m_mat.group(1))]
    assert len(lean_rows) == N and lean_rows == rows, f"targetMatrix mismatch between {fname} and {lean_name}"


def main():
    print("=== VERIFIER 1 (PYTHON STDLIB, ZERO-FLOAT) ===")
    verify_sha256_manifest()

    for fname, lean_name, kind, N, exp_gates, exp_depth in SPECS:
        path = os.path.join(DATA_DIR, fname)
        gxor_gates, sxor_gates, outs, perm, rows = parse_data_file(path)
        assert len(rows) == N, f"Row count mismatch in {fname}"
        identity = [1 << i for i in range(N)]

        if kind == "gxor":
            assert len(gxor_gates) == exp_gates, f"Gate count {len(gxor_gates)} != {exp_gates}"
            assert outs is not None and len(outs) == N
            for k, (w_idx, a, b) in enumerate(gxor_gates):
                assert w_idx == N + k, f"Non-sequential wire {w_idx}"
                assert 0 <= a < w_idx and 0 <= b < w_idx and a != b
            for o in outs:
                assert 0 <= o < N + len(gxor_gates)

            def eval_circ(bits):
                w = list(bits)
                for _, a, b in gxor_gates:
                    w.append(w[a] ^ w[b])
                return [w[o] for o in outs]

            dp = [0] * N
            for _, a, b in gxor_gates:
                dp.append(max(dp[a], dp[b]) + 1)
            depth = max(dp[o] for o in outs)
        else:
            assert len(sxor_gates) == exp_gates, f"s-XOR gate count {len(sxor_gates)} != {exp_gates}"
            assert perm is not None and len(perm) == N and sorted(perm) == list(range(N))
            for d, s in sxor_gates:
                assert 0 <= d < N and 0 <= s < N and d != s

            def eval_circ(bits):
                reg = list(bits)
                for d, s in sxor_gates:
                    reg[d] ^= reg[s]
                return [reg[perm[i]] for i in range(N)]

            dp = [0] * N
            for d, s in sxor_gates:
                dp[d] = max(dp[d], dp[s]) + 1
            depth = max(dp)

        assert depth == exp_depth, f"Depth {depth} != {exp_depth} in {fname}"

        M_eval = [0] * N
        for k in range(N):
            ek = [1 if i == k else 0 for i in range(N)]
            yk = eval_circ(ek)
            assert eval_circ(yk) == ek, f"Circuit not involutory on e_{k} in {fname}"
            for r in range(N):
                if yk[r]:
                    M_eval[r] |= 1 << k

        assert M_eval == rows, f"Circuit matrix != ROW matrix in {fname}"
        assert mat_mul_gf2(M_eval, M_eval, N) == identity, f"M^2 != I in {fname}"
        checked = verify_all_69_minors(M_eval, N)

        extra = ""
        if N == 16:
            min_bn = 99
            for x in range(1, 1 << 16):
                y = mat_vec_gf2(M_eval, x, 16)
                bn = nibble_weight(x) + nibble_weight(y)
                if bn < min_bn:
                    min_bn = bn
            assert min_bn == 5, f"Exhaustive branch number {min_bn} != 5"
            extra = " | Exhaustive BN(65535)=5"

        verify_lean_sync(fname, lean_name, kind, N, gxor_gates, sxor_gates, outs, perm, rows)
        print(
            f"[PASS] {fname:26s} | N={N:2d} | {exp_gates:2d} {kind:4s} | depth={depth} "
            f"| M^2=I | 69/69 MDS | Lean sync OK{extra}"
        )

    print("ALL 6 CIRCUITS PASSED PYTHON VERIFIER + SHA-256 + LEAN SYNC!")


if __name__ == "__main__":
    main()
