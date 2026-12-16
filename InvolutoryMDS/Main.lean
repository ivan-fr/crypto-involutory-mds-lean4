import InvolutoryMDS.Cert32_d4_73
import InvolutoryMDS.Cert32_d5_69
import InvolutoryMDS.Cert32_d6_68_sxor
import InvolutoryMDS.Cert32_d3_87
import InvolutoryMDS.Cert16_d4_38
import InvolutoryMDS.Cert16_d5_37

/-!
# Master Theorem: All 6 Verified Low-Latency Involutory MDS Diffusion Circuits

This module combines the six end-to-end pure-kernel Lean 4.37.0 proofs into a
single master theorem `all_six_involutory_mds_circuits_verified`, covering:
1. `Cert32_d4_73`: 32×32 involutory MDS, 73 g-XORs, exact depth 4 (world record).
2. `Cert32_d5_69`: 32×32 involutory MDS, 69 g-XORs, exact depth 5 (depth-5 Pareto record).
3. `Cert32_d6_68_sxor`: 32×32 involutory MDS, 68 strict in-place s-XORs (zero ancilla), exact depth 6.
4. `Cert32_d3_87`: 32×32 involutory MDS, 87 g-XORs, exact depth 3 (168-ones Hadamard involution).
5. `Cert16_d4_38`: 16×16 involutory MDS, 38 g-XORs, exact depth 4 (world record).
6. `Cert16_d5_37`: 16×16 involutory MDS, 37 g-XORs, exact depth 5 (depth-5 Pareto point).
-/

namespace InvolutoryMDS

/-- Master theorem certifying gate count, exact depth, DAG / in-place validity,
    GF(2)-linearity, exact involutivity, optimal differential & linear branch number 5,
    and full MDS property across all six diffusion circuits simultaneously. -/
theorem all_six_involutory_mds_circuits_verified :
    -- 1. 32×32, 73 g-XOR, exact depth 4
    (Cert32_d4_73.circuit.gates.length = 73 ∧
     gxorDepth Cert32_d4_73.circuit = 4 ∧
     validGxor Cert32_d4_73.circuit = true ∧
     (∀ x y : BitVec 32, Cert32_d4_73.evalCircuit (x ^^^ y) =
       Cert32_d4_73.evalCircuit x ^^^ Cert32_d4_73.evalCircuit y) ∧
     (∀ x : BitVec 32, Cert32_d4_73.evalCircuit (Cert32_d4_73.evalCircuit x) = x) ∧
     (∀ x : BitVec 32, x ≠ 0#32 → byteWeight x + byteWeight (Cert32_d4_73.evalCircuit x) ≥ 5) ∧
     FullMDS (w := 8) Cert32_d4_73.targetMatrix) ∧
    -- 2. 32×32, 69 g-XOR, exact depth 5
    (Cert32_d5_69.circuit.gates.length = 69 ∧
     gxorDepth Cert32_d5_69.circuit = 5 ∧
     validGxor Cert32_d5_69.circuit = true ∧
     (∀ x y : BitVec 32, Cert32_d5_69.evalCircuit (x ^^^ y) =
       Cert32_d5_69.evalCircuit x ^^^ Cert32_d5_69.evalCircuit y) ∧
     (∀ x : BitVec 32, Cert32_d5_69.evalCircuit (Cert32_d5_69.evalCircuit x) = x) ∧
     (∀ x : BitVec 32, x ≠ 0#32 → byteWeight x + byteWeight (Cert32_d5_69.evalCircuit x) ≥ 5) ∧
     FullMDS (w := 8) Cert32_d5_69.targetMatrix) ∧
    -- 3. 32×32, 68 strict in-place s-XOR (zero ancilla), exact depth 6
    (Cert32_d6_68_sxor.circuit.gates.length = 68 ∧
     sxorDepth Cert32_d6_68_sxor.circuit = 6 ∧
     validSxor Cert32_d6_68_sxor.circuit = true ∧
     (∀ g ∈ Cert32_d6_68_sxor.circuit.gates, g.dst < 32 ∧ g.src < 32 ∧ g.dst ≠ g.src) ∧
     (∀ x y : BitVec 32, Cert32_d6_68_sxor.evalCircuit (x ^^^ y) =
       Cert32_d6_68_sxor.evalCircuit x ^^^ Cert32_d6_68_sxor.evalCircuit y) ∧
     (∀ x : BitVec 32, Cert32_d6_68_sxor.evalCircuit (Cert32_d6_68_sxor.evalCircuit x) = x) ∧
     (∀ x : BitVec 32, x ≠ 0#32 → byteWeight x + byteWeight (Cert32_d6_68_sxor.evalCircuit x) ≥ 5) ∧
     FullMDS (w := 8) Cert32_d6_68_sxor.targetMatrix) ∧
    -- 4. 32×32, 87 g-XOR, exact depth 3 (168-ones Hadamard involution)
    (Cert32_d3_87.circuit.gates.length = 87 ∧
     gxorDepth Cert32_d3_87.circuit = 3 ∧
     validGxor Cert32_d3_87.circuit = true ∧
     (∀ x y : BitVec 32, Cert32_d3_87.evalCircuit (x ^^^ y) =
       Cert32_d3_87.evalCircuit x ^^^ Cert32_d3_87.evalCircuit y) ∧
     (∀ x : BitVec 32, Cert32_d3_87.evalCircuit (Cert32_d3_87.evalCircuit x) = x) ∧
     (∀ x : BitVec 32, x ≠ 0#32 → byteWeight x + byteWeight (Cert32_d3_87.evalCircuit x) ≥ 5) ∧
     FullMDS (w := 8) Cert32_d3_87.targetMatrix) ∧
    -- 5. 16×16, 38 g-XOR, exact depth 4
    (Cert16_d4_38.circuit.gates.length = 38 ∧
     gxorDepth Cert16_d4_38.circuit = 4 ∧
     validGxor Cert16_d4_38.circuit = true ∧
     (∀ x y : BitVec 16, Cert16_d4_38.evalCircuit (x ^^^ y) =
       Cert16_d4_38.evalCircuit x ^^^ Cert16_d4_38.evalCircuit y) ∧
     (∀ x : BitVec 16, Cert16_d4_38.evalCircuit (Cert16_d4_38.evalCircuit x) = x) ∧
     (∀ x : BitVec 16, x ≠ 0#16 → nibbleWeight x + nibbleWeight (Cert16_d4_38.evalCircuit x) ≥ 5) ∧
     FullMDS (w := 4) Cert16_d4_38.targetMatrix) ∧
    -- 6. 16×16, 37 g-XOR, exact depth 5
    (Cert16_d5_37.circuit.gates.length = 37 ∧
     gxorDepth Cert16_d5_37.circuit = 5 ∧
     validGxor Cert16_d5_37.circuit = true ∧
     (∀ x y : BitVec 16, Cert16_d5_37.evalCircuit (x ^^^ y) =
       Cert16_d5_37.evalCircuit x ^^^ Cert16_d5_37.evalCircuit y) ∧
     (∀ x : BitVec 16, Cert16_d5_37.evalCircuit (Cert16_d5_37.evalCircuit x) = x) ∧
     (∀ x : BitVec 16, x ≠ 0#16 → nibbleWeight x + nibbleWeight (Cert16_d5_37.evalCircuit x) ≥ 5) ∧
     FullMDS (w := 4) Cert16_d5_37.targetMatrix) :=
  ⟨⟨Cert32_d4_73.gate_count, Cert32_d4_73.exact_depth, Cert32_d4_73.valid_dag,
    Cert32_d4_73.linear, Cert32_d4_73.involutive,
    Cert32_d4_73.diff_branch_number_ge_5, Cert32_d4_73.full_mds⟩,
   ⟨Cert32_d5_69.gate_count, Cert32_d5_69.exact_depth, Cert32_d5_69.valid_dag,
    Cert32_d5_69.linear, Cert32_d5_69.involutive,
    Cert32_d5_69.diff_branch_number_ge_5, Cert32_d5_69.full_mds⟩,
   ⟨Cert32_d6_68_sxor.gate_count, Cert32_d6_68_sxor.exact_depth,
    Cert32_d6_68_sxor.valid_strict_inplace, Cert32_d6_68_sxor.all_gates_in_place,
    Cert32_d6_68_sxor.linear, Cert32_d6_68_sxor.involutive,
    Cert32_d6_68_sxor.diff_branch_number_ge_5, Cert32_d6_68_sxor.full_mds⟩,
   ⟨Cert32_d3_87.gate_count, Cert32_d3_87.exact_depth, Cert32_d3_87.valid_dag,
    Cert32_d3_87.linear, Cert32_d3_87.involutive,
    Cert32_d3_87.diff_branch_number_ge_5, Cert32_d3_87.full_mds⟩,
   ⟨Cert16_d4_38.gate_count, Cert16_d4_38.exact_depth, Cert16_d4_38.valid_dag,
    Cert16_d4_38.linear, Cert16_d4_38.involutive,
    Cert16_d4_38.diff_branch_number_ge_5, Cert16_d4_38.full_mds⟩,
   ⟨Cert16_d5_37.gate_count, Cert16_d5_37.exact_depth, Cert16_d5_37.valid_dag,
    Cert16_d5_37.linear, Cert16_d5_37.involutive,
    Cert16_d5_37.diff_branch_number_ge_5, Cert16_d5_37.full_mds⟩⟩

end InvolutoryMDS
