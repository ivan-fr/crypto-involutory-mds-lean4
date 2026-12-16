import InvolutoryMDS.MDS

/-!
# Formal Certificate: 16×16 Involutory MDS: 37 g-XORs, exact depth 5 (depth-5 Pareto point)

Source data file: `data/inv16_gxor_37_depth5.txt`.
Every theorem below is proved 100% inside the Lean 4.37.0 kernel with zero
`sorry`, zero `axiom`, and zero `native_decide`.
-/

namespace InvolutoryMDS.Cert16_d5_37

/-- Exact `37`-gate `g-XOR` circuit from `data/inv16_gxor_37_depth5.txt`. -/
def circuit : GxorCircuit 16 where
  gates := [
    ⟨1, 8⟩,
    ⟨3, 7⟩,
    ⟨4, 16⟩,
    ⟨2, 9⟩,
    ⟨0, 11⟩,
    ⟨5, 19⟩,
    ⟨3, 10⟩,
    ⟨6, 14⟩,
    ⟨20, 23⟩,
    ⟨17, 20⟩,
    ⟨0, 12⟩,
    ⟨18, 25⟩,
    ⟨24, 27⟩,
    ⟨7, 15⟩,
    ⟨6, 22⟩,
    ⟨5, 13⟩,
    ⟨22, 31⟩,
    ⟨27, 31⟩,
    ⟨21, 33⟩,
    ⟨1, 21⟩,
    ⟨23, 35⟩,
    ⟨30, 36⟩,
    ⟨0, 16⟩,
    ⟨29, 38⟩,
    ⟨35, 39⟩,
    ⟨26, 27⟩,
    ⟨38, 41⟩,
    ⟨4, 41⟩,
    ⟨19, 32⟩,
    ⟨41, 44⟩,
    ⟨2, 30⟩,
    ⟨29, 46⟩,
    ⟨19, 26⟩,
    ⟨18, 48⟩,
    ⟨46, 49⟩,
    ⟨15, 20⟩,
    ⟨46, 51⟩
  ]
  outs := [49, 32, 24, 39, 42, 33, 36, 47, 45, 28, 40, 50, 43, 34, 37, 52]

/-- Direct Boolean gate-level evaluation of `inv16_d5_37`. -/
def evalCircuit (x : BitVec 16) : BitVec 16 := evalGxor circuit x

/-- Target `16 × 16` binary matrix from `data/inv16_gxor_37_depth5.txt`. -/
def targetMatrix : List (BitVec 16) := [
  0x1317#16,
  0x2428#16,
  0x4841#16,
  0x8183#16,
  0x1899#16,
  0x29bb#16,
  0x4266#16,
  0x84cc#16,
  0x3fb6#16,
  0x41da#16,
  0x83a5#16,
  0x175b#16,
  0x198a#16,
  0x2b9f#16,
  0x462e#16,
  0x8c4d#16
]

/-- Exact GF(2) inverses of all 16 `4 × 4` block submatrices. -/
def inv1 : Fin 4 → Fin 4 → List (BitVec 4)
  | 0, 0 => [0x4#4, 0xc#4, 0x9#4, 0x2#4]
  | 0, 1 => [0x1#4, 0x2#4, 0x4#4, 0x8#4]
  | 0, 2 => [0x8#4, 0x9#4, 0x2#4, 0x4#4]
  | 0, 3 => [0x1#4, 0x2#4, 0x4#4, 0x8#4]
  | 1, 0 => [0xe#4, 0x3#4, 0x7#4, 0xf#4]
  | 1, 1 => [0xe#4, 0x3#4, 0x7#4, 0xf#4]
  | 1, 2 => [0x3#4, 0x4#4, 0x8#4, 0x1#4]
  | 1, 3 => [0x1#4, 0x2#4, 0x4#4, 0x8#4]
  | 2, 0 => [0xa#4, 0xf#4, 0xe#4, 0xd#4]
  | 2, 1 => [0x5#4, 0xe#4, 0xd#4, 0xa#4]
  | 2, 2 => [0x2#4, 0x6#4, 0xc#4, 0x9#4]
  | 2, 3 => [0x8#4, 0x9#4, 0x2#4, 0x4#4]
  | 3, 0 => [0x6#4, 0xa#4, 0x5#4, 0xb#4]
  | 3, 1 => [0x3#4, 0x4#4, 0x8#4, 0x1#4]
  | 3, 2 => [0xe#4, 0x3#4, 0x7#4, 0xf#4]
  | 3, 3 => [0x1#4, 0x2#4, 0x4#4, 0x8#4]

/-- Exact GF(2) inverses of all 36 `8 × 8` block submatrices. -/
def inv2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (BitVec 8)
  | 0, 1, 0, 1 => [0xca#8, 0x5f#8, 0xbe#8, 0x6d#8, 0x2a#8, 0x6f#8, 0xce#8, 0x9d#8]
  | 0, 1, 0, 2 => [0x38#8, 0x49#8, 0x82#8, 0x14#8, 0x79#8, 0x8b#8, 0x16#8, 0x3c#8]
  | 0, 1, 0, 3 => [0x99#8, 0xbb#8, 0x66#8, 0xcc#8, 0x45#8, 0xce#8, 0x9d#8, 0x2a#8]
  | 0, 1, 1, 2 => [0xcb#8, 0x5d#8, 0xba#8, 0x65#8, 0x6d#8, 0xa7#8, 0x5f#8, 0xbe#8]
  | 0, 1, 1, 3 => [0x33#8, 0x44#8, 0x88#8, 0x11#8, 0x32#8, 0x46#8, 0x8c#8, 0x19#8]
  | 0, 1, 2, 3 => [0x55#8, 0xee#8, 0xdd#8, 0xaa#8, 0xba#8, 0xdf#8, 0xae#8, 0x5d#8]
  | 0, 2, 0, 1 => [0x67#8, 0xa8#8, 0x51#8, 0xb3#8, 0x9f#8, 0xb1#8, 0x63#8, 0xc7#8]
  | 0, 2, 0, 2 => [0x3f#8, 0x41#8, 0x83#8, 0x17#8, 0x76#8, 0x8a#8, 0x15#8, 0x3b#8]
  | 0, 2, 0, 3 => [0xed#8, 0x37#8, 0x7f#8, 0xfe#8, 0xa4#8, 0xfc#8, 0xe9#8, 0xd2#8]
  | 0, 2, 1, 2 => [0xd5#8, 0x7e#8, 0xfd#8, 0xea#8, 0xe2#8, 0x36#8, 0x7c#8, 0xf9#8]
  | 0, 2, 1, 3 => [0x37#8, 0x48#8, 0x81#8, 0x13#8, 0x36#8, 0x4a#8, 0x85#8, 0x1b#8]
  | 0, 2, 2, 3 => [0x37#8, 0x48#8, 0x81#8, 0x13#8, 0x7e#8, 0x83#8, 0x17#8, 0x3f#8]
  | 0, 3, 0, 1 => [0xef#8, 0x31#8, 0x73#8, 0xf7#8, 0xac#8, 0xf5#8, 0xeb#8, 0xd6#8]
  | 0, 3, 0, 2 => [0x39#8, 0x4b#8, 0x86#8, 0x1c#8, 0x7a#8, 0x8f#8, 0x1e#8, 0x3d#8]
  | 0, 3, 0, 3 => [0xcc#8, 0x55#8, 0xbb#8, 0x66#8, 0x23#8, 0x64#8, 0xc8#8, 0x91#8]
  | 0, 3, 1, 2 => [0x72#8, 0x86#8, 0x1c#8, 0x39#8, 0x31#8, 0x42#8, 0x84#8, 0x18#8]
  | 0, 3, 1, 3 => [0xee#8, 0x33#8, 0x77#8, 0xff#8, 0xef#8, 0x31#8, 0x73#8, 0xf7#8]
  | 0, 3, 2, 3 => [0x66#8, 0xaa#8, 0x55#8, 0xbb#8, 0xcd#8, 0x57#8, 0xbf#8, 0x6e#8]
  | 1, 2, 0, 1 => [0xc5#8, 0x5e#8, 0xbd#8, 0x6a#8, 0xcb#8, 0x5d#8, 0xba#8, 0x65#8]
  | 1, 2, 0, 2 => [0x47#8, 0xc8#8, 0x91#8, 0x23#8, 0xcb#8, 0x5d#8, 0xba#8, 0x65#8]
  | 1, 2, 0, 3 => [0x7f#8, 0x81#8, 0x13#8, 0x37#8, 0x49#8, 0xcb#8, 0x96#8, 0x2c#8]
  | 1, 2, 1, 2 => [0x64#8, 0xac#8, 0x59#8, 0xb2#8, 0xaf#8, 0xf1#8, 0xe3#8, 0xd7#8]
  | 1, 2, 1, 3 => [0xed#8, 0x37#8, 0x7f#8, 0xfe#8, 0x12#8, 0x26#8, 0x4c#8, 0x89#8]
  | 1, 2, 2, 3 => [0x92#8, 0xb6#8, 0x6c#8, 0xc9#8, 0xc8#8, 0x59#8, 0xb2#8, 0x64#8]
  | 1, 3, 0, 1 => [0xfa#8, 0x1f#8, 0x3e#8, 0x7d#8, 0xf4#8, 0x1c#8, 0x39#8, 0x72#8]
  | 1, 3, 0, 2 => [0x12#8, 0x26#8, 0x4c#8, 0x89#8, 0x25#8, 0x6e#8, 0xcd#8, 0x9a#8]
  | 1, 3, 0, 3 => [0x88#8, 0x99#8, 0x22#8, 0x44#8, 0xcd#8, 0x57#8, 0xbf#8, 0x6e#8]
  | 1, 3, 1, 2 => [0x89#8, 0x9b#8, 0x26#8, 0x4c#8, 0x98#8, 0xb9#8, 0x62#8, 0xc4#8]
  | 1, 3, 1, 3 => [0x11#8, 0x22#8, 0x44#8, 0x88#8, 0x98#8, 0xb9#8, 0x62#8, 0xc4#8]
  | 1, 3, 2, 3 => [0x11#8, 0x22#8, 0x44#8, 0x88#8, 0x89#8, 0x9b#8, 0x26#8, 0x4c#8]
  | 2, 3, 0, 1 => [0x54#8, 0xec#8, 0xd9#8, 0xa2#8, 0xbd#8, 0xd7#8, 0xaf#8, 0x5e#8]
  | 2, 3, 0, 2 => [0xcf#8, 0x51#8, 0xb3#8, 0x67#8, 0x34#8, 0x4c#8, 0x89#8, 0x12#8]
  | 2, 3, 0, 3 => [0x18#8, 0x29#8, 0x42#8, 0x84#8, 0xbd#8, 0xd7#8, 0xaf#8, 0x5e#8]
  | 2, 3, 1, 2 => [0x51#8, 0xe2#8, 0xd4#8, 0xa8#8, 0x2f#8, 0x61#8, 0xc3#8, 0x97#8]
  | 2, 3, 1, 3 => [0xc6#8, 0x5a#8, 0xb5#8, 0x6b#8, 0x7b#8, 0x8d#8, 0x1a#8, 0x35#8]
  | 2, 3, 2, 3 => [0x9c#8, 0xb5#8, 0x6b#8, 0xc6#8, 0x4a#8, 0xcf#8, 0x9e#8, 0x2d#8]
  | _, _, _, _ => idMat 8

theorem gate_count : circuit.gates.length = 37 := rfl

theorem exact_depth : gxorDepth circuit = 5 := rfl

theorem valid_dag : validGxor circuit = true := rfl

theorem matrix_eq : gxorMatrix circuit = targetMatrix := rfl

theorem matrix_involutory : matMul targetMatrix targetMatrix = idMat 16 := rfl

private theorem check_inv1 : checkInv1 (w := 4) targetMatrix inv1 = true := rfl

private theorem check_inv2_row_0_1 : checkInv2Row (w := 4) targetMatrix inv2 0 1 = true := rfl

private theorem check_inv2_row_0_2 : checkInv2Row (w := 4) targetMatrix inv2 0 2 = true := rfl

private theorem check_inv2_row_0_3 : checkInv2Row (w := 4) targetMatrix inv2 0 3 = true := rfl

private theorem check_inv2_row_1_2 : checkInv2Row (w := 4) targetMatrix inv2 1 2 = true := rfl

private theorem check_inv2_row_1_3 : checkInv2Row (w := 4) targetMatrix inv2 1 3 = true := rfl

private theorem check_inv2_row_2_3 : checkInv2Row (w := 4) targetMatrix inv2 2 3 = true := rfl

theorem mds_cert_ok : checkMDSCert (w := 4) targetMatrix inv1 inv2 = true :=
  checkMDSCert_of_parts (w := 4) targetMatrix inv1 inv2 matrix_involutory check_inv1
    check_inv2_row_0_1 check_inv2_row_0_2 check_inv2_row_0_3
    check_inv2_row_1_2 check_inv2_row_1_3 check_inv2_row_2_3

/-- Exact GF(2)-linearity directly on the Boolean gate circuit `evalCircuit`. -/
theorem linear : ∀ x y : BitVec 16, evalCircuit (x ^^^ y) = evalCircuit x ^^^ evalCircuit y :=
  fun x y => evalGxor_linear circuit x y

/-- Exact involutivity directly on the Boolean gate circuit `evalCircuit`. -/
theorem involutive : ∀ x : BitVec 16, evalCircuit (evalCircuit x) = x :=
  evalGxor_involutive circuit targetMatrix matrix_eq matrix_involutory

/-- Exact Differential Branch Number ≥ 5 directly on `evalCircuit`. -/
theorem diff_branch_number_ge_5 :
    ∀ x : BitVec 16, x ≠ 0#16 → nibbleWeight x + nibbleWeight (evalCircuit x) ≥ 5 := by
  intro x hx
  unfold evalCircuit
  rw [evalGxor_eq_matVecMul, matrix_eq]
  exact diff_branch_number_of_cert (w := 4) targetMatrix inv1 inv2 mds_cert_ok x hx

/-- Exact Differential Branch Number = 5 attainment witness on `evalCircuit`. -/
theorem diff_branch_number_attained :
    ∃ x : BitVec 16, x ≠ 0#16 ∧ nibbleWeight x + nibbleWeight (evalCircuit x) = 5 :=
  branch_number_attained (w := 4) (by omega) evalCircuit diff_branch_number_ge_5

/-- Exact Linear Branch Number ≥ 5 on the adjoint `targetMatrix^T`. -/
theorem linear_branch_number_ge_5 :
    ∀ u : BitVec 16, u ≠ 0#16 →
      nibbleWeight u + nibbleWeight (matVecMul 16 (transposeMat 16 targetMatrix) u) ≥ 5 :=
  linear_branch_number_of_cert (w := 4) targetMatrix inv1 inv2 mds_cert_ok

/-- Exact GF(2) adjoint identity tying `evalCircuit` to `transposeMat targetMatrix`. -/
theorem evalCircuit_adjoint (u x : BitVec 16) :
    dotGF2 u (evalCircuit x) = dotGF2 (matVecMul 16 (transposeMat 16 targetMatrix) u) x := by
  unfold evalCircuit
  rw [evalGxor_eq_matVecMul, matrix_eq]
  exact dotGF2_transpose 16 targetMatrix u x

/-- Full MDS property: all 69/69 square block submatrices are injective over GF(2). -/
theorem full_mds : FullMDS (w := 4) targetMatrix :=
  fullMDS_of_cert (w := 4) targetMatrix inv1 inv2 mds_cert_ok

end InvolutoryMDS.Cert16_d5_37
