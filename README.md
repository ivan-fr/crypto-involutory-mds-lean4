# Low-Latency Involutory MDS Diffusion Circuits — Pure-Kernel Lean 4.37.0 Verification

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Paper:** [`paper/Involutory_MDS_LowLatency_Lean4.pdf`](paper/Involutory_MDS_LowLatency_Lean4.pdf) (AMS LaTeX, 8 pages)  
**Toolchain:** Pure **Lean 4.37.0** (`leanprover/lean4:v4.37.0`, core standard library only — zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms)

---

## Certified Area–Latency Pareto Frontier

All six involutory MDS diffusion circuits below are constructed over the commutative trinomial quotient ring $R_8 = \mathbb{F}_2[x]/(x^8 + x^2 + 1) \cong \mathbb{F}_2[x]/((x^4+x+1)^2)$ (for $32\times 32$) or $\mathbb{F}_{2^4} = \mathbb{F}_2[x]/(x^4+x+1)$ (for $16\times 16$) and formally certified end-to-end directly on their Boolean XOR gate lists in Lean 4.37.0:

| Circuit File (`data/`) | Lean Certificate | Dim. | Gate Model | Exact Depth | XORs | Prior Benchmark | Highlight |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| `inv32_gxor_73_depth4.txt` | `InvolutoryMDS/Cert32_d4_73.lean` | $32\times 32$ | `g-XOR` | **4** | **73** | 78 (Li et al., *ToSC 2019*) | **World record (−5 XORs, −6.4%)** |
| `inv32_gxor_69_depth5.txt` | `InvolutoryMDS/Cert32_d5_69.lean` | $32\times 32$ | `g-XOR` | **5** | **69** | 70 unconstrained (*DCC 2021*) | **New depth-5 Pareto record** |
| `inv32_sxor_68_depth6.txt` | `InvolutoryMDS/Cert32_d6_68_sxor.lean` | $32\times 32$ | strict `s-XOR` | **6** | **68** | 70 (*DCC 2021*) / 68 unc. | **0-ancilla 32-wire CNOT @ depth 6** |
| `inv32_gxor_87_depth3.txt` | `InvolutoryMDS/Cert32_d3_87.lean` | $32\times 32$ | `g-XOR` | **3** | **87** | 88 (*ToSC 2019*) / 86 heur.* | **−1 vs. *ToSC 2019* (168-ones Hadamard)** |
| `inv16_gxor_38_depth4.txt` | `InvolutoryMDS/Cert16_d4_38.lean` | $16\times 16$ | `g-XOR` | **4** | **38** | 40 (Li et al., *ToSC 2019*) | **World record (−2 XORs, −5.0%)** |
| `inv16_gxor_37_depth5.txt` | `InvolutoryMDS/Cert16_d5_37.lean` | $16\times 16$ | `g-XOR` | **5** | **37** | 40 @ d4 / 35 unc. (*DCC 2021*) | **New depth-5 Pareto point** |

*\*Scholarly attribution note:* Subsequent heuristic search in the literature has reached 86 XORs at depth 3; accordingly, `inv32_gxor_87_depth3.txt` is presented transparently as a 1-XOR improvement over Li et al. (*ToSC 2019*) arising from the new ultra-sparse 168-ones ring Hadamard involution $H(1,x,x^{-1},x^7)$ (maximum row weight 7), not as an overall global depth-3 record.

---

## What the Lean 4.37.0 Kernel Proves (Zero Gaps)

For every circuit, the master theorem `InvolutoryMDS.all_six_involutory_mds_circuits_verified` in [`InvolutoryMDS/Main.lean`](InvolutoryMDS/Main.lean) proves directly on the Boolean gate evaluator `evalCircuit : BitVec N → BitVec N`:

1. **Exact gate count**: `circuit.gates.length ∈ {73, 69, 68, 87, 38, 37}`.
2. **Exact circuit depth**: `gxorDepth circuit ∈ {4, 5, 3, 4, 5}` and `sxorDepth circuit = 6`.
3. **Structural validity**: Topological DAG validity (`validGxor`) for all five `g-XOR` circuits, and strict zero-ancilla in-place register validity (`∀ g ∈ circuit.gates, g.dst < 32 ∧ g.src < 32 ∧ g.dst ≠ g.src` plus bijective wire permutation) for the 68-gate `s-XOR` circuit.
4. **$\mathbb{F}_2$-Linearity**: `∀ x y : BitVec N, evalCircuit (x ^^^ y) = evalCircuit x ^^^ evalCircuit y`.
5. **Exact involutivity**: `∀ x : BitVec N, evalCircuit (evalCircuit x) = x`.
6. **Optimal Differential & Linear Branch Number 5**:
   - `∀ x ≠ 0, byteWeight x + byteWeight (evalCircuit x) ≥ 5` (and `nibbleWeight` for $N=16$), attained at `x = e_0`.
   - `∀ u ≠ 0, byteWeight u + byteWeight (Mᵀ u) ≥ 5`, tied via the exact $\mathbb{F}_2$ adjoint identity `dotGF2 u (evalCircuit x) = dotGF2 (Mᵀ u) x`.
7. **Full MDS (all 69/69 square block submatrices injective)**: Every $1\times 1$ (16), $2\times 2$ (36), $3\times 3$ (16), and $4\times 4$ (1) block submatrix is proved injective over $\mathbb{F}_2$.

Every audited theorem in [`InvolutoryMDS/Audit.lean`](InvolutoryMDS/Audit.lean) depends strictly on standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).

---

## Reproducing All Verifications Locally

### 1. Pure-Kernel Lean 4.37.0 Build & Axiom Audit (~20s clean build)
```bash
lake build
lake env lean InvolutoryMDS/Audit.lean
```

### 2. Verifier 1 — Zero-Dependency Python (SHA-256 + 69/69 MDS + Lean↔`data/` Sync)
```bash
python3 python/verify_circuits.py
```

### 3. Verifier 2 — Strict C99 (`-std=c99 -O2 -Wall -Wextra -Werror`)
```bash
gcc -std=c99 -O2 -Wall -Wextra -Werror c99/verify_circuits.c -o verify_circuits
./verify_circuits data
```

### 4. Verifier 3 — Pure-Stdlib Julia (Zero Floats)
```bash
julia --startup-file=no julia/verify_circuits.jl
```

### 5. Paper Figures & AMS LaTeX PDF
```bash
python3 python/generate_figures.py
cd paper && pdflatex Involutory_MDS_LowLatency_Lean4.tex && pdflatex Involutory_MDS_LowLatency_Lean4.tex
```

---

## Repository Structure

```text
.
├── .github/workflows/ci.yml              # 5-job CI (Python, C99, Julia, Lean 4.37.0, LaTeX)
├── data/
│   ├── inv32_gxor_73_depth4.txt          # 32x32, 73 g-XOR, exact depth 4
│   ├── inv32_gxor_69_depth5.txt          # 32x32, 69 g-XOR, exact depth 5
│   ├── inv32_sxor_68_depth6.txt          # 32x32, 68 strict s-XOR (0 ancilla), exact depth 6
│   ├── inv32_gxor_87_depth3.txt          # 32x32, 87 g-XOR, exact depth 3 (168-ones Hadamard)
│   ├── inv16_gxor_38_depth4.txt          # 16x16, 38 g-XOR, exact depth 4
│   ├── inv16_gxor_37_depth5.txt          # 16x16, 37 g-XOR, exact depth 5
│   └── SHA256SUMS.txt
├── InvolutoryMDS.lean                    # Root Lean 4.37.0 library
├── InvolutoryMDS/
│   ├── Core.lean                         # BitVec GF(2) ops, G-XOR & strict S-XOR semantics
│   ├── Linear.lean                       # Symbolic soundness, linearity, involutivity, adjoint
│   ├── MDS.lean                          # Involutory MDS reduction & 69/69 submatrix theorem
│   ├── Cert32_d4_73.lean                 # Formal certificate: 73 g-XOR @ d4
│   ├── Cert32_d5_69.lean                 # Formal certificate: 69 g-XOR @ d5
│   ├── Cert32_d6_68_sxor.lean            # Formal certificate: 68 strict s-XOR @ d6
│   ├── Cert32_d3_87.lean                 # Formal certificate: 87 g-XOR @ d3
│   ├── Cert16_d4_38.lean                 # Formal certificate: 38 g-XOR @ d4
│   ├── Cert16_d5_37.lean                 # Formal certificate: 37 g-XOR @ d5
│   ├── Main.lean                         # Combined master theorem across all 6 circuits
│   └── Audit.lean                        # #print axioms audit
├── python/
│   ├── verify_circuits.py                # Verifier 1 (stdlib + SHA-256 + Lean↔data sync)
│   └── generate_figures.py               # Reproducible vector PDF figures
├── c99/verify_circuits.c                 # Verifier 2 (strict C99)
├── julia/verify_circuits.jl              # Verifier 3 (pure-stdlib Julia)
├── paper/
│   ├── Involutory_MDS_LowLatency_Lean4.tex
│   ├── Involutory_MDS_LowLatency_Lean4.pdf
│   ├── fig_pareto_frontier.pdf
│   ├── fig_matrix_sparsity.pdf
│   └── fig_depth_profiles.pdf
├── CITATION.cff
├── LICENSE
├── lean-toolchain
└── lakefile.toml
```

---

## License

Released under the [MIT License](LICENSE).
