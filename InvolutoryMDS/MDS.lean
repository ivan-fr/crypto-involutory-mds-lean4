import InvolutoryMDS.Linear

/-!
# Involutory MDS Branch Number and Full Block-Submatrix Invertibility

This module proves the core cryptographic theorem in pure Lean 4.37.0 kernel logic:
Given any `4w × 4w` binary matrix `M` certified by `checkMDSCert M inv1 inv2 = true`
(verifying `M * M = I` and two-sided inverses for all 16 `1 × 1` and 36 `2 × 2`
block submatrices), we deduce:
1. **Differential Branch Number = 5**:
   `∀ x ≠ 0, wordWeight x + wordWeight (M x) ≥ 5` (and attained at `x = e_0`).
2. **Linear Branch Number = 5** (for the exact GF(2) adjoint `M^T`):
   `∀ u ≠ 0, wordWeight u + wordWeight (M^T u) ≥ 5` (and attained at `u = e_0`).
3. **Full MDS Property (all 69/69 square block submatrices injective)**:
   Every `1×1` (16), `2×2` (36), `3×3` (16), and `4×4` (1) block submatrix of `M`
   is injective over GF(2).
-/

namespace InvolutoryMDS

/-! ## 1. `Fin 4` Helpers, Block Concatenation, and Block Submatrices -/

/-- Pure-core disjunction for `Fin 4`, enabling clean `rcases fin4_eq x with rfl | rfl | rfl | rfl`. -/
theorem fin4_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

theorem fin4_mul_add_lt (r : Fin 4) {w i : Nat} (hi : i < w) : r.val * w + i < 4 * w := by
  rcases fin4_eq r with rfl | rfl | rfl | rfl <;> change _ * w + i < 4 * w <;> omega

/-- Concatenate two `w`-bit words into a `(2 * w)`-bit vector. -/
def concat2 {w : Nat} (a b : BitVec w) : BitVec (2 * w) :=
  ofBits (2 * w) (fun i => if i < w then a.getLsbD i else b.getLsbD (i - w))

/-- Concatenate three `w`-bit words into a `(3 * w)`-bit vector. -/
def concat3 {w : Nat} (a b c : BitVec w) : BitVec (3 * w) :=
  ofBits (3 * w) (fun i =>
    if i < w then a.getLsbD i
    else if i < 2 * w then b.getLsbD (i - w)
    else c.getLsbD (i - 2 * w))

/-- Extract the `w × w` `(r, c)` block submatrix of a `(4 * w) × (4 * w)` matrix `M`. -/
def submatrix1 {w : Nat} (M : List (BitVec (4 * w))) (r c : Fin 4) : List (BitVec w) :=
  List.ofFn (fun i : Fin w => blockOf (M.getD (r.val * w + i.val) 0#(4 * w)) c)

/-- Extract the `(2 * w) × (2 * w)` block submatrix at rows `(r0, r1)` and cols `(c0, c1)`. -/
def submatrix2 {w : Nat} (M : List (BitVec (4 * w))) (r0 r1 c0 c1 : Fin 4) :
    List (BitVec (2 * w)) :=
  List.ofFn (fun i : Fin (2 * w) =>
    let row :=
      if i.val < w then M.getD (r0.val * w + i.val) 0#(4 * w)
      else M.getD (r1.val * w + (i.val - w)) 0#(4 * w)
    concat2 (blockOf row c0) (blockOf row c1))

/-- Extract the `(3 * w) × (3 * w)` block submatrix at rows `(r0, r1, r2)` and cols `(c0, c1, c2)`. -/
def submatrix3 {w : Nat} (M : List (BitVec (4 * w))) (r0 r1 r2 c0 c1 c2 : Fin 4) :
    List (BitVec (3 * w)) :=
  List.ofFn (fun i : Fin (3 * w) =>
    let row :=
      if i.val < w then M.getD (r0.val * w + i.val) 0#(4 * w)
      else if i.val < 2 * w then M.getD (r1.val * w + (i.val - w)) 0#(4 * w)
      else M.getD (r2.val * w + (i.val - 2 * w)) 0#(4 * w)
    concat3 (blockOf row c0) (blockOf row c1) (blockOf row c2))

/-- Canonical list of all 6 ordered pairs `(i, j)` with `0 ≤ i < j < 4`. -/
def pairs2 : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Modular checker for all 16 `1×1` block inverses. -/
def checkInv1 {w : Nat} (M : List (BitVec (4 * w)))
    (inv1 : Fin 4 → Fin 4 → List (BitVec w)) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all (fun r =>
    ([0, 1, 2, 3] : List (Fin 4)).all (fun c =>
      let A := submatrix1 M r c
      let B := inv1 r c
      (matMul B A == idMat w) && (matMul A B == idMat w)))

/-- Modular checker for one row-pair `(r0, r1)` of the 36 `2×2` block inverses (6 checks). -/
def checkInv2Row {w : Nat} (M : List (BitVec (4 * w)))
    (inv2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (BitVec (2 * w)))
    (r0 r1 : Fin 4) : Bool :=
  pairs2.all (fun q =>
    let A := submatrix2 M r0 r1 q.1 q.2
    let B := inv2 r0 r1 q.1 q.2
    (matMul B A == idMat (2 * w)) && (matMul A B == idMat (2 * w)))

/-- Kernel-decidable MDS + involutivity certificate checker using precomputed
    two-sided inverses for all 16 `1×1` and 36 `2×2` block submatrices. -/
def checkMDSCert {w : Nat} (M : List (BitVec (4 * w)))
    (inv1 : Fin 4 → Fin 4 → List (BitVec w))
    (inv2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (BitVec (2 * w))) : Bool :=
  (matMul M M == idMat (4 * w)) &&
  checkInv1 M inv1 &&
  pairs2.all (fun p => checkInv2Row M inv2 p.1 p.2)

/-- Assemble `checkMDSCert = true` from modular kernel-verified components. -/
theorem checkMDSCert_of_parts {w : Nat} (M : List (BitVec (4 * w)))
    (inv1 : Fin 4 → Fin 4 → List (BitVec w))
    (inv2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (BitVec (2 * w)))
    (hsq : matMul M M = idMat (4 * w))
    (h1 : checkInv1 M inv1 = true)
    (h01 : checkInv2Row M inv2 0 1 = true)
    (h02 : checkInv2Row M inv2 0 2 = true)
    (h03 : checkInv2Row M inv2 0 3 = true)
    (h12 : checkInv2Row M inv2 1 2 = true)
    (h13 : checkInv2Row M inv2 1 3 = true)
    (h23 : checkInv2Row M inv2 2 3 = true) :
    checkMDSCert M inv1 inv2 = true := by
  unfold checkMDSCert
  rw [hsq, beq_self_eq_true, h1]
  simp only [pairs2, List.all_cons, List.all_nil, Bool.true_and, Bool.and_true]
  rw [h01, h02, h03, h12, h13, h23]
  rfl

/-! ## 2. Block-Level Bit and Inner-Product Lemmas -/

theorem blockOf_getLsbD {w : Nat} (x : BitVec (4 * w)) (b : Fin 4) (i : Nat) :
    (blockOf x b).getLsbD i = if i < w then x.getLsbD (b.val * w + i) else false :=
  ofBits_getLsbD w _ i

theorem concat2_getLsbD {w : Nat} (a b : BitVec w) (i : Nat) :
    (concat2 a b).getLsbD i =
      if i < 2 * w then (if i < w then a.getLsbD i else b.getLsbD (i - w)) else false :=
  ofBits_getLsbD (2 * w) _ i

theorem concat3_getLsbD {w : Nat} (a b c : BitVec w) (i : Nat) :
    (concat3 a b c).getLsbD i =
      if i < 3 * w then
        (if i < w then a.getLsbD i
         else if i < 2 * w then b.getLsbD (i - w)
         else c.getLsbD (i - 2 * w))
      else false :=
  ofBits_getLsbD (3 * w) _ i

theorem concat2_eq_zero_iff {w : Nat} (a b : BitVec w) :
    concat2 a b = 0#(2 * w) ↔ a = 0#w ∧ b = 0#w := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h1 : (concat2 a b).getLsbD i = (0#(2 * w)).getLsbD i := congrArg (·.getLsbD i) h
      have hi2 : i < 2 * w := by omega
      simp only [concat2_getLsbD, hi2, hi, ↓reduceIte, BitVec.getLsbD_zero] at h1 ⊢
      exact h1
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h1 : (concat2 a b).getLsbD (w + i) = (0#(2 * w)).getLsbD (w + i) :=
        congrArg (·.getLsbD (w + i)) h
      have hi2 : w + i < 2 * w := by omega
      have hge : ¬(w + i < w) := by omega
      have hsub : w + i - w = i := by omega
      simp only [concat2_getLsbD, hi2, hge, hsub, ↓reduceIte, BitVec.getLsbD_zero] at h1 ⊢
      exact h1
  · rintro ⟨ha, hb⟩
    subst ha; subst hb
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [concat2_getLsbD, hi, ↓reduceIte, BitVec.getLsbD_zero]
    split <;> rfl

theorem eq_zero_iff_blocks_zero {w : Nat} (x : BitVec (4 * w)) :
    x = 0#(4 * w) ↔
      blockOf x 0 = 0#w ∧ blockOf x 1 = 0#w ∧ blockOf x 2 = 0#w ∧ blockOf x 3 = 0#w := by
  constructor
  · intro hx
    subst hx
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [blockOf_getLsbD, hi, ↓reduceIte, BitVec.getLsbD_zero])
  · rintro ⟨h0, h1, h2, h3⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_zero]
    by_cases c0 : i < w
    · have h := congrArg (·.getLsbD i) h0
      have heq : (0 : Fin 4).val * w + i = i := by change 0 * w + i = i; omega
      simp only [blockOf_getLsbD, c0, ↓reduceIte, heq, BitVec.getLsbD_zero] at h
      exact h
    · by_cases c1 : i < 2 * w
      · have hj : i - w < w := by omega
        have h := congrArg (·.getLsbD (i - w)) h1
        have heq : (1 : Fin 4).val * w + (i - w) = i := by change 1 * w + (i - w) = i; omega
        simp only [blockOf_getLsbD, hj, ↓reduceIte, heq, BitVec.getLsbD_zero] at h
        exact h
      · by_cases c2 : i < 3 * w
        · have hj : i - 2 * w < w := by omega
          have h := congrArg (·.getLsbD (i - 2 * w)) h2
          have heq : (2 : Fin 4).val * w + (i - 2 * w) = i := by change 2 * w + (i - 2 * w) = i; omega
          simp only [blockOf_getLsbD, hj, ↓reduceIte, heq, BitVec.getLsbD_zero] at h
          exact h
        · have hj : i - 3 * w < w := by omega
          have h := congrArg (·.getLsbD (i - 3 * w)) h3
          have heq : (3 : Fin 4).val * w + (i - 3 * w) = i := by change 3 * w + (i - 3 * w) = i; omega
          simp only [blockOf_getLsbD, hj, ↓reduceIte, heq, BitVec.getLsbD_zero] at h
          exact h

theorem parityBits_split (k len m : Nat) :
    parityBits (k + len) m =
      (parityBits k m ^^ parityBits len (ofBits len (fun i => m.testBit (k + i))).toNat) := by
  induction len with
  | zero =>
    simp [parityBits]
  | succ len ih =>
    have hadd : k + (len + 1) = (k + len) + 1 := by omega
    rw [hadd]
    simp only [parityBits]
    rw [ih]
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    have hlt : len < len + 1 := Nat.lt_succ_self len
    simp only [hlt, ↓reduceIte]
    have hcongr :
        parityBits len (ofBits (len + 1) (fun i => m.testBit (k + i))).toNat =
        parityBits len (ofBits len (fun i => m.testBit (k + i))).toNat := by
      apply parityBits_congr
      intro i hi
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD, testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      have hi1 : i < len + 1 := Nat.lt_succ_of_lt hi
      simp only [hi, hi1, ↓reduceIte]
    rw [hcongr]
    cases m.testBit (k + len) <;> cases parityBits k m <;>
      cases parityBits len (ofBits len (fun i => m.testBit (k + i))).toNat <;> rfl

theorem dotGF2_block_chunk {w : Nat} (a b : BitVec (4 * w)) (k : Fin 4) :
    parityBits w (ofBits w (fun i => (a &&& b).toNat.testBit (k.val * w + i))).toNat =
      dotGF2 (blockOf a k) (blockOf b k) := by
  simp only [dotGF2]
  apply parityBits_congr
  intro i hi
  rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
  rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and]
  rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, blockOf_getLsbD, blockOf_getLsbD]
  simp only [hi, ↓reduceIte]

theorem dotGF2_four_blocks {w : Nat} (a b : BitVec (4 * w)) :
    dotGF2 a b =
      (dotGF2 (blockOf a 0) (blockOf b 0) ^^
       dotGF2 (blockOf a 1) (blockOf b 1) ^^
       dotGF2 (blockOf a 2) (blockOf b 2) ^^
       dotGF2 (blockOf a 3) (blockOf b 3)) := by
  let m : Nat := (a &&& b).toNat
  have s4 : parityBits (4 * w) m =
      (parityBits (3 * w) m ^^ parityBits w (ofBits w (fun i => m.testBit (3 * w + i))).toNat) := by
    rw [show 4 * w = 3 * w + w by omega, parityBits_split]
  have s3 : parityBits (3 * w) m =
      (parityBits (2 * w) m ^^ parityBits w (ofBits w (fun i => m.testBit (2 * w + i))).toNat) := by
    rw [show 3 * w = 2 * w + w by omega, parityBits_split]
  have s2 : parityBits (2 * w) m =
      (parityBits (1 * w) m ^^ parityBits w (ofBits w (fun i => m.testBit (1 * w + i))).toNat) := by
    rw [show 2 * w = 1 * w + w by omega, parityBits_split]
  have s1 : parityBits (1 * w) m =
      parityBits w (ofBits w (fun i => m.testBit (0 * w + i))).toNat := by
    rw [show 1 * w = 0 * w + w by omega, parityBits_split]
    simp [parityBits]
  change parityBits (4 * w) m = _
  rw [s4, s3, s2, s1]
  have c0 := dotGF2_block_chunk a b 0
  have c1 := dotGF2_block_chunk a b 1
  have c2 := dotGF2_block_chunk a b 2
  have c3 := dotGF2_block_chunk a b 3
  change parityBits w (ofBits w (fun i => m.testBit (0 * w + i))).toNat = _ at c0
  change parityBits w (ofBits w (fun i => m.testBit (1 * w + i))).toNat = _ at c1
  change parityBits w (ofBits w (fun i => m.testBit (2 * w + i))).toNat = _ at c2
  change parityBits w (ofBits w (fun i => m.testBit (3 * w + i))).toNat = _ at c3
  rw [c0, c1, c2, c3]

theorem dotGF2_concat2 {w : Nat} (a0 a1 b0 b1 : BitVec w) :
    dotGF2 (concat2 a0 a1) (concat2 b0 b1) = (dotGF2 a0 b0 ^^ dotGF2 a1 b1) := by
  simp only [dotGF2]
  let m : Nat := (concat2 a0 a1 &&& concat2 b0 b1).toNat
  change parityBits (2 * w) m = _
  have h2 : 2 * w = w + w := by omega
  rw [h2, parityBits_split]
  have hl : parityBits w m = parityBits w (a0 &&& b0).toNat := by
    apply parityBits_congr
    intro i hi
    have hi2 : i < 2 * w := by omega
    show (concat2 a0 a1 &&& concat2 b0 b1).toNat.testBit i = (a0 &&& b0).toNat.testBit i
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, concat2_getLsbD, concat2_getLsbD]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and]
    simp only [hi2, hi, ↓reduceIte]
  have hr : parityBits w (ofBits w (fun i => m.testBit (w + i))).toNat =
      parityBits w (a1 &&& b1).toNat := by
    apply parityBits_congr
    intro i hi
    have hi2 : w + i < 2 * w := by omega
    have hge : ¬(w + i < w) := by omega
    have hsub : w + i - w = i := by omega
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    show (if i < w then (concat2 a0 a1 &&& concat2 b0 b1).toNat.testBit (w + i) else false) =
      (a1 &&& b1).toNat.testBit i
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, concat2_getLsbD, concat2_getLsbD]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and]
    simp only [hi, hi2, hge, hsub, ↓reduceIte]
  rw [hl, hr]

/-! ## 3. Submatrix Restriction Lemmas -/

theorem submatrix1_getD {w : Nat} (M : List (BitVec (4 * w))) (r c : Fin 4) (i : Nat) :
    (submatrix1 M r c).getD i 0#w =
      if i < w then blockOf (M.getD (r.val * w + i) 0#(4 * w)) c else 0#w := by
  simp only [submatrix1, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

theorem submatrix2_getD {w : Nat} (M : List (BitVec (4 * w))) (r0 r1 c0 c1 : Fin 4) (i : Nat) :
    (submatrix2 M r0 r1 c0 c1).getD i 0#(2 * w) =
      if i < 2 * w then
        let row :=
          if i < w then M.getD (r0.val * w + i) 0#(4 * w)
          else M.getD (r1.val * w + (i - w)) 0#(4 * w)
        concat2 (blockOf row c0) (blockOf row c1)
      else 0#(2 * w) := by
  simp only [submatrix2, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

theorem submatrix3_getD {w : Nat} (M : List (BitVec (4 * w)))
    (r0 r1 r2 c0 c1 c2 : Fin 4) (i : Nat) :
    (submatrix3 M r0 r1 r2 c0 c1 c2).getD i 0#(3 * w) =
      if i < 3 * w then
        let row :=
          if i < w then M.getD (r0.val * w + i) 0#(4 * w)
          else if i < 2 * w then M.getD (r1.val * w + (i - w)) 0#(4 * w)
          else M.getD (r2.val * w + (i - 2 * w)) 0#(4 * w)
        concat3 (blockOf row c0) (blockOf row c1) (blockOf row c2)
      else 0#(3 * w) := by
  simp only [submatrix3, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

/-- If `x` is supported on a single block `c`, then block `r` of `M x` is `M_{r,c} * x_c`. -/
theorem blockOf_matVecMul_support1 {w : Nat} (M : List (BitVec (4 * w)))
    (x : BitVec (4 * w)) (r c : Fin 4)
    (hsupp : ∀ b : Fin 4, b ≠ c → blockOf x b = 0#w) :
    blockOf (matVecMul (4 * w) M x) r = matVecMul w (submatrix1 M r c) (blockOf x c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hri : r.val * w + i < 4 * w := fin4_mul_add_lt r hi
  simp only [blockOf_getLsbD, matVecMul_getLsbD, submatrix1_getD, hi, hri, ↓reduceIte]
  rw [dotGF2_four_blocks]
  rcases fin4_eq c with rfl | rfl | rfl | rfl
  · rw [hsupp 1 (by decide), hsupp 2 (by decide), hsupp 3 (by decide)]
    simp [dotGF2_zero_right]
  · rw [hsupp 0 (by decide), hsupp 2 (by decide), hsupp 3 (by decide)]
    simp [dotGF2_zero_right]
  · rw [hsupp 0 (by decide), hsupp 1 (by decide), hsupp 3 (by decide)]
    simp [dotGF2_zero_right]
  · rw [hsupp 0 (by decide), hsupp 1 (by decide), hsupp 2 (by decide)]
    simp [dotGF2_zero_right]

/-- If `x` is supported on two distinct blocks `{c0, c1}`, then blocks `(r0, r1)` of `M x`
    equal `M_{(r0,r1),(c0,c1)} * (x_{c0}, x_{c1})`. -/
theorem concat2_matVecMul_support2 {w : Nat} (M : List (BitVec (4 * w)))
    (x : BitVec (4 * w)) (r0 r1 c0 c1 : Fin 4) (hc : c0 < c1)
    (hsupp : ∀ b : Fin 4, b ≠ c0 → b ≠ c1 → blockOf x b = 0#w) :
    concat2 (blockOf (matVecMul (4 * w) M x) r0) (blockOf (matVecMul (4 * w) M x) r1) =
      matVecMul (2 * w) (submatrix2 M r0 r1 c0 c1) (concat2 (blockOf x c0) (blockOf x c1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [concat2_getLsbD, matVecMul_getLsbD, submatrix2_getD, hi, ↓reduceIte]
  have hdot : ∀ row : BitVec (4 * w),
      dotGF2 row x =
        dotGF2 (concat2 (blockOf row c0) (blockOf row c1)) (concat2 (blockOf x c0) (blockOf x c1)) := by
    intro row
    rw [dotGF2_concat2, dotGF2_four_blocks]
    rcases fin4_eq c0 with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq c1 with rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; exact absurd hc (by decide))
      | (rw [hsupp 2 (by decide) (by decide), hsupp 3 (by decide) (by decide)]; simp [dotGF2_zero_right])
      | (rw [hsupp 1 (by decide) (by decide), hsupp 3 (by decide) (by decide)]; simp [dotGF2_zero_right])
      | (rw [hsupp 1 (by decide) (by decide), hsupp 2 (by decide) (by decide)]; simp [dotGF2_zero_right])
      | (rw [hsupp 0 (by decide) (by decide), hsupp 3 (by decide) (by decide)]; simp [dotGF2_zero_right])
      | (rw [hsupp 0 (by decide) (by decide), hsupp 2 (by decide) (by decide)]; simp [dotGF2_zero_right])
      | (rw [hsupp 0 (by decide) (by decide), hsupp 1 (by decide) (by decide)]; simp [dotGF2_zero_right])
  by_cases hiw : i < w
  · have hri : r0.val * w + i < 4 * w := fin4_mul_add_lt r0 hiw
    simp only [hiw, ↓reduceIte, blockOf_getLsbD, matVecMul_getLsbD, hri]
    exact hdot (M.getD (r0.val * w + i) 0#(4 * w))
  · have hiw' : i - w < w := by omega
    have hri : r1.val * w + (i - w) < 4 * w := fin4_mul_add_lt r1 hiw'
    simp only [hiw, hiw', ↓reduceIte, blockOf_getLsbD, matVecMul_getLsbD, hri]
    exact hdot (M.getD (r1.val * w + (i - w)) 0#(4 * w))

/-! ## 4. General Branch-Number Theorem for Involutory MDS Maps -/

theorem wordWeight_le_four {w : Nat} (x : BitVec (4 * w)) : wordWeight x ≤ 4 := by
  unfold wordWeight
  split <;> split <;> split <;> split <;> omega

theorem wordWeight_eq_zero_iff {w : Nat} (x : BitVec (4 * w)) :
    wordWeight x = 0 ↔ x = 0#(4 * w) := by
  rw [eq_zero_iff_blocks_zero]
  unfold wordWeight
  constructor
  · intro h
    have h0 : (blockOf x 0 != 0#w) = false := by
      cases hc : (blockOf x 0 != 0#w) <;> simp_all
    have h1 : (blockOf x 1 != 0#w) = false := by
      cases hc : (blockOf x 1 != 0#w) <;> simp_all
    have h2 : (blockOf x 2 != 0#w) = false := by
      cases hc : (blockOf x 2 != 0#w) <;> simp_all
    have h3 : (blockOf x 3 != 0#w) = false := by
      cases hc : (blockOf x 3 != 0#w) <;> simp_all
    simp only [bne_eq_false_iff_eq] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    simp [h0, h1, h2, h3]

private theorem exists_support1 {w : Nat} (x : BitVec (4 * w)) (hw : wordWeight x = 1) :
    ∃ c : Fin 4, blockOf x c ≠ 0#w ∧ ∀ b : Fin 4, b ≠ c → blockOf x b = 0#w := by
  unfold wordWeight at hw
  by_cases b0 : blockOf x 0 = 0#w <;>
  by_cases b1 : blockOf x 1 = 0#w <;>
  by_cases b2 : blockOf x 2 = 0#w <;>
  by_cases b3 : blockOf x 3 = 0#w <;>
  simp [b0, b1, b2, b3] at hw
  · exact ⟨3, b3, fun b hb => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨2, b2, fun b hb => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨1, b1, fun b hb => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨0, b0, fun b hb => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩

private theorem exists_zero_block {w : Nat} (y : BitVec (4 * w)) (hw : wordWeight y ≤ 3) :
    ∃ r : Fin 4, blockOf y r = 0#w := by
  unfold wordWeight at hw
  by_cases b0 : blockOf y 0 = 0#w
  · exact ⟨0, b0⟩
  · by_cases b1 : blockOf y 1 = 0#w
    · exact ⟨1, b1⟩
    · by_cases b2 : blockOf y 2 = 0#w
      · exact ⟨2, b2⟩
      · by_cases b3 : blockOf y 3 = 0#w
        · exact ⟨3, b3⟩
        · simp [b0, b1, b2, b3] at hw

private theorem exists_support2 {w : Nat} (x : BitVec (4 * w)) (hw : wordWeight x = 2) :
    ∃ c0 c1 : Fin 4, c0 < c1 ∧ (blockOf x c0 ≠ 0#w ∨ blockOf x c1 ≠ 0#w) ∧
      ∀ b : Fin 4, b ≠ c0 → b ≠ c1 → blockOf x b = 0#w := by
  unfold wordWeight at hw
  by_cases b0 : blockOf x 0 = 0#w <;>
  by_cases b1 : blockOf x 1 = 0#w <;>
  by_cases b2 : blockOf x 2 = 0#w <;>
  by_cases b3 : blockOf x 3 = 0#w <;>
  simp [b0, b1, b2, b3] at hw
  · exact ⟨2, 3, by decide, Or.inl b2,
      fun b h1 h2 => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨1, 3, by decide, Or.inl b1,
      fun b h1 h2 => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨1, 2, by decide, Or.inl b1,
      fun b h1 h2 => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨0, 3, by decide, Or.inl b0,
      fun b h1 h2 => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨0, 2, by decide, Or.inl b0,
      fun b h1 h2 => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩
  · exact ⟨0, 1, by decide, Or.inl b0,
      fun b h1 h2 => by rcases fin4_eq b with rfl | rfl | rfl | rfl <;> simp_all⟩

private theorem exists_two_zero_blocks {w : Nat} (y : BitVec (4 * w)) (hw : wordWeight y ≤ 2) :
    ∃ r0 r1 : Fin 4, r0 < r1 ∧ blockOf y r0 = 0#w ∧ blockOf y r1 = 0#w := by
  unfold wordWeight at hw
  by_cases b0 : blockOf y 0 = 0#w <;>
  by_cases b1 : blockOf y 1 = 0#w <;>
  by_cases b2 : blockOf y 2 = 0#w <;>
  by_cases b3 : blockOf y 3 = 0#w <;>
  simp [b0, b1, b2, b3] at hw
  · exact ⟨0, 1, by decide, b0, b1⟩
  · exact ⟨0, 1, by decide, b0, b1⟩
  · exact ⟨0, 1, by decide, b0, b1⟩
  · exact ⟨0, 1, by decide, b0, b1⟩
  · exact ⟨0, 2, by decide, b0, b2⟩
  · exact ⟨0, 2, by decide, b0, b2⟩
  · exact ⟨0, 3, by decide, b0, b3⟩
  · exact ⟨1, 2, by decide, b1, b2⟩
  · exact ⟨1, 2, by decide, b1, b2⟩
  · exact ⟨1, 3, by decide, b1, b3⟩
  · exact ⟨2, 3, by decide, b2, b3⟩

/-- Core algebraic theorem: any involutory `4w × 4w` matrix whose `1×1` and `2×2` block
    submatrices are all injective has exact word branch number at least 5. -/
theorem involutory_branch_number_ge_five {w : Nat} (M : List (BitVec (4 * w)))
    (hinv : ∀ x : BitVec (4 * w), matVecMul (4 * w) M (matVecMul (4 * w) M x) = x)
    (h1 : ∀ r c : Fin 4, ∀ v : BitVec w, matVecMul w (submatrix1 M r c) v = 0#w → v = 0#w)
    (h2 : ∀ r0 r1 c0 c1 : Fin 4, r0 < r1 → c0 < c1 → ∀ v : BitVec (2 * w),
      matVecMul (2 * w) (submatrix2 M r0 r1 c0 c1) v = 0#(2 * w) → v = 0#(2 * w)) :
    ∀ x : BitVec (4 * w), x ≠ 0#(4 * w) →
      wordWeight x + wordWeight (matVecMul (4 * w) M x) ≥ 5 := by
  have no_1_3 : ∀ u : BitVec (4 * w), wordWeight u = 1 →
      wordWeight (matVecMul (4 * w) M u) ≤ 3 → False := by
    intro u hwu hwy
    obtain ⟨c, hne, hsupp⟩ := exists_support1 u hwu
    obtain ⟨r, hr0⟩ := exists_zero_block (matVecMul (4 * w) M u) hwy
    have heq := blockOf_matVecMul_support1 M u r c hsupp
    rw [hr0] at heq
    exact hne (h1 r c (blockOf u c) heq.symm)
  intro x hx
  let y := matVecMul (4 * w) M x
  have hy_ne : y ≠ 0#(4 * w) := by
    intro hy0
    have hxx := hinv x
    rw [show matVecMul (4 * w) M x = y from rfl, hy0, matVecMul_zero] at hxx
    exact hx hxx.symm
  have hwx_pos : wordWeight x ≥ 1 := by
    have hne0 : wordWeight x ≠ 0 := mt (wordWeight_eq_zero_iff x).mp hx
    omega
  have hwy_pos : wordWeight y ≥ 1 := by
    have hne0 : wordWeight y ≠ 0 := mt (wordWeight_eq_zero_iff y).mp hy_ne
    omega
  have hwx_le : wordWeight x ≤ 4 := wordWeight_le_four x
  by_cases hge : wordWeight x + wordWeight y ≥ 5
  · exact hge
  · exfalso
    have hsum : wordWeight x + wordWeight y ≤ 4 := by omega
    have hcases : wordWeight x = 1 ∨ wordWeight x = 2 ∨ wordWeight x = 3 := by omega
    rcases hcases with h1x | h2x | h3x
    · exact no_1_3 x h1x (by change wordWeight y ≤ 3; omega)
    · obtain ⟨c0, c1, hc, hne, hsupp⟩ := exists_support2 x h2x
      obtain ⟨r0, r1, hr, hr0, hr1⟩ := exists_two_zero_blocks y (by omega)
      have heq := concat2_matVecMul_support2 M x r0 r1 c0 c1 hc hsupp
      rw [show matVecMul (4 * w) M x = y from rfl, hr0, hr1] at heq
      have hz : concat2 (0#w) (0#w) = 0#(2 * w) := (concat2_eq_zero_iff 0#w 0#w).mpr ⟨rfl, rfl⟩
      rw [hz] at heq
      have hv0 := h2 r0 r1 c0 c1 hr hc (concat2 (blockOf x c0) (blockOf x c1)) heq.symm
      have ⟨hc0, hc1⟩ := (concat2_eq_zero_iff (blockOf x c0) (blockOf x c1)).mp hv0
      rcases hne with hne0 | hne1
      · exact hne0 hc0
      · exact hne1 hc1
    · have hwy1 : wordWeight y = 1 := by omega
      have hmy : matVecMul (4 * w) M y = x := hinv x
      have hwmy : wordWeight (matVecMul (4 * w) M y) ≤ 3 := by rw [hmy]; omega
      exact no_1_3 y hwy1 hwmy

/-! ## 5. Adjointness, Certificate Soundness, and All 69/69 Submatrices -/

private theorem transpose_submatrix1_eq {w : Nat} (M : List (BitVec (4 * w))) (r c : Fin 4) :
    submatrix1 (transposeMat (4 * w) M) r c = transposeMat w (submatrix1 M c r) := by
  apply List.ext_getElem?
  intro i
  simp only [submatrix1, transposeMat, List.getElem?_ofFn]
  by_cases hi : i < w
  · simp only [hi, ↓reduceDIte, Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hri : r.val * w + i < 4 * w := fin4_mul_add_lt r hi
    have hcj : c.val * w + j < 4 * w := fin4_mul_add_lt c hj
    simp only [blockOf_getLsbD, ofBits_getLsbD, hi, hj, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hri, ↓reduceDIte, Option.getD_some, hcj]
  · simp only [hi, ↓reduceDIte]

private theorem transpose_submatrix2_eq {w : Nat} (M : List (BitVec (4 * w)))
    (r0 r1 c0 c1 : Fin 4) :
    submatrix2 (transposeMat (4 * w) M) r0 r1 c0 c1 =
      transposeMat (2 * w) (submatrix2 M c0 c1 r0 r1) := by
  apply List.ext_getElem?
  intro i
  simp only [submatrix2, transposeMat, List.getElem?_ofFn]
  by_cases hi : i < 2 * w
  · simp only [hi, ↓reduceDIte, Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [concat2_getLsbD, ofBits_getLsbD, hj, ↓reduceIte]
    by_cases hiw : i < w <;> by_cases hjw : j < w
    · have hri : r0.val * w + i < 4 * w := fin4_mul_add_lt r0 hiw
      have hcj : c0.val * w + j < 4 * w := fin4_mul_add_lt c0 hjw
      simp only [hi, hiw, hjw, ↓reduceIte, blockOf_getLsbD, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hri, hj, ↓reduceDIte, Option.getD_some, ofBits_getLsbD, hcj,
        concat2_getLsbD]
    · have hjw' : j - w < w := by omega
      have hri : r0.val * w + i < 4 * w := fin4_mul_add_lt r0 hiw
      have hcj : c1.val * w + (j - w) < 4 * w := fin4_mul_add_lt c1 hjw'
      simp only [hi, hiw, hjw, hjw', ↓reduceIte, blockOf_getLsbD, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hri, hj, ↓reduceDIte, Option.getD_some, ofBits_getLsbD, hcj,
        concat2_getLsbD]
    · have hiw' : i - w < w := by omega
      have hri : r1.val * w + (i - w) < 4 * w := fin4_mul_add_lt r1 hiw'
      have hcj : c0.val * w + j < 4 * w := fin4_mul_add_lt c0 hjw
      simp only [hi, hiw, hiw', hjw, ↓reduceIte, blockOf_getLsbD, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hri, hj, ↓reduceDIte, Option.getD_some, ofBits_getLsbD, hcj,
        concat2_getLsbD]
    · have hiw' : i - w < w := by omega
      have hjw' : j - w < w := by omega
      have hri : r1.val * w + (i - w) < 4 * w := fin4_mul_add_lt r1 hiw'
      have hcj : c1.val * w + (j - w) < 4 * w := fin4_mul_add_lt c1 hjw'
      simp only [hi, hiw, hiw', hjw, hjw', ↓reduceIte, blockOf_getLsbD, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hri, hj, ↓reduceDIte, Option.getD_some, ofBits_getLsbD, hcj,
        concat2_getLsbD]
  · simp only [hi, ↓reduceDIte]

private theorem injective_of_left_inv {d : Nat} (A B : List (BitVec d))
    (h : matMul B A = idMat d) :
    ∀ v : BitVec d, matVecMul d A v = 0#d → v = 0#d := by
  intro v hv
  have h1 : matVecMul d (matMul B A) v = matVecMul d B (matVecMul d A v) :=
    matVecMul_matMul d B A v
  rw [h, matVecMul_idMat, hv, matVecMul_zero] at h1
  exact h1

private theorem transpose_injective_of_right_inv {d : Nat} (A B : List (BitVec d))
    (h : matMul A B = idMat d) :
    ∀ u : BitVec d, matVecMul d (transposeMat d A) u = 0#d → u = 0#d := by
  intro u hu
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_zero]
  have h1 : u.getLsbD i = dotGF2 u (basisVec d i) := by
    rw [dotGF2_comm, dotGF2_basisVec hi]
  rw [h1]
  have h2 : basisVec d i = matVecMul d A (matVecMul d B (basisVec d i)) := by
    rw [← matVecMul_matMul, h, matVecMul_idMat]
  rw [h2, dotGF2_transpose, hu, dotGF2_zero_left]

private theorem transpose_involutive {n : Nat} (M : List (BitVec n))
    (hsq : matMul M M = idMat n) :
    ∀ u : BitVec n, matVecMul n (transposeMat n M) (matVecMul n (transposeMat n M) u) = u := by
  intro u
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← dotGF2_basisVec hi, dotGF2_comm, ← dotGF2_transpose, ← dotGF2_transpose]
  rw [← matVecMul_matMul, hsq, matVecMul_idMat, dotGF2_comm, dotGF2_basisVec hi]

private theorem mem_fin4_list (x : Fin 4) : x ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  rcases fin4_eq x with rfl | rfl | rfl | rfl <;> decide

private theorem mem_pairs2_of_lt (a b : Fin 4) (h : a < b) : (a, b) ∈ pairs2 := by
  rcases fin4_eq a with rfl | rfl | rfl | rfl <;>
  rcases fin4_eq b with rfl | rfl | rfl | rfl <;>
    first | (exfalso; exact absurd h (by decide)) | decide

/-- From `checkMDSCert M inv1 inv2 = true`, extract differential branch number ≥ 5. -/
theorem diff_branch_number_of_cert {w : Nat} (M : List (BitVec (4 * w)))
    (inv1 : Fin 4 → Fin 4 → List (BitVec w))
    (inv2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (BitVec (2 * w)))
    (hcert : checkMDSCert M inv1 inv2 = true) :
    ∀ x : BitVec (4 * w), x ≠ 0#(4 * w) →
      wordWeight x + wordWeight (matVecMul (4 * w) M x) ≥ 5 := by
  unfold checkMDSCert checkInv1 checkInv2Row at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨hsq, h1cert⟩, h2cert⟩
  apply involutory_branch_number_ge_five M
  · intro x
    rw [← matVecMul_matMul, hsq, matVecMul_idMat]
  · intro r c
    have hrc := (h1cert r (mem_fin4_list r) c (mem_fin4_list c)).1
    exact injective_of_left_inv (submatrix1 M r c) (inv1 r c) hrc
  · intro r0 r1 c0 c1 hr hc
    have hrc := (h2cert (r0, r1) (mem_pairs2_of_lt r0 r1 hr) (c0, c1) (mem_pairs2_of_lt c0 c1 hc)).1
    exact injective_of_left_inv (submatrix2 M r0 r1 c0 c1) (inv2 r0 r1 c0 c1) hrc

/-- From `checkMDSCert M inv1 inv2 = true`, extract linear branch number ≥ 5 (for `M^T`). -/
theorem linear_branch_number_of_cert {w : Nat} (M : List (BitVec (4 * w)))
    (inv1 : Fin 4 → Fin 4 → List (BitVec w))
    (inv2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (BitVec (2 * w)))
    (hcert : checkMDSCert M inv1 inv2 = true) :
    ∀ u : BitVec (4 * w), u ≠ 0#(4 * w) →
      wordWeight u + wordWeight (matVecMul (4 * w) (transposeMat (4 * w) M) u) ≥ 5 := by
  unfold checkMDSCert checkInv1 checkInv2Row at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨hsq, h1cert⟩, h2cert⟩
  apply involutory_branch_number_ge_five (transposeMat (4 * w) M)
  · exact transpose_involutive M hsq
  · intro r c
    rw [transpose_submatrix1_eq]
    have hcr := (h1cert c (mem_fin4_list c) r (mem_fin4_list r)).2
    exact transpose_injective_of_right_inv (submatrix1 M c r) (inv1 c r) hcr
  · intro r0 r1 c0 c1 hr hc
    rw [transpose_submatrix2_eq]
    have hcr := (h2cert (c0, c1) (mem_pairs2_of_lt c0 c1 hc) (r0, r1) (mem_pairs2_of_lt r0 r1 hr)).2
    exact transpose_injective_of_right_inv (submatrix2 M c0 c1 r0 r1) (inv2 c0 c1 r0 r1) hcr

/-- Exact attainment of branch number 5 for any `w > 0`: witnessed by `x = e_0`. -/
theorem branch_number_attained {w : Nat} (hw : 0 < w) (f : BitVec (4 * w) → BitVec (4 * w))
    (hge : ∀ x : BitVec (4 * w), x ≠ 0#(4 * w) → wordWeight x + wordWeight (f x) ≥ 5) :
    ∃ x : BitVec (4 * w), x ≠ 0#(4 * w) ∧ wordWeight x + wordWeight (f x) = 5 := by
  have hne : basisVec (4 * w) 0 ≠ 0#(4 * w) := by
    intro h0
    have hb := congrArg (·.getLsbD 0) h0
    have hlt : 0 < 4 * w := by omega
    rw [basisVec_getLsbD (4 * w) 0 0 hlt] at hb
    simp at hb
  refine ⟨basisVec (4 * w) 0, hne, ?_⟩
  have h5 := hge (basisVec (4 * w) 0) hne
  have hle := wordWeight_le_four (f (basisVec (4 * w) 0))
  have hb0 : blockOf (basisVec (4 * w) 0) 0 ≠ 0#w := by
    intro h0
    have hb := congrArg (·.getLsbD 0) h0
    have hlt : 0 < 4 * w := by omega
    simp only [blockOf_getLsbD, hw, ↓reduceIte, Fin.val_zero, Nat.zero_mul, Nat.zero_add,
      basisVec_getLsbD (4 * w) 0 0 hlt, decide_true, BitVec.getLsbD_zero] at hb
    cases hb
  have hb1 : blockOf (basisVec (4 * w) 0) 1 = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt : 0 < 4 * w := by omega
    have hne0 : (1 : Fin 4).val * w + i ≠ 0 := by change 1 * w + i ≠ 0; omega
    simp only [blockOf_getLsbD, hi, ↓reduceIte, basisVec_getLsbD (4 * w) 0 _ hlt,
      BitVec.getLsbD_zero, decide_eq_false_iff_not]
    exact hne0
  have hb2 : blockOf (basisVec (4 * w) 0) 2 = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt : 0 < 4 * w := by omega
    have hne0 : (2 : Fin 4).val * w + i ≠ 0 := by change 2 * w + i ≠ 0; omega
    simp only [blockOf_getLsbD, hi, ↓reduceIte, basisVec_getLsbD (4 * w) 0 _ hlt,
      BitVec.getLsbD_zero, decide_eq_false_iff_not]
    exact hne0
  have hb3 : blockOf (basisVec (4 * w) 0) 3 = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt : 0 < 4 * w := by omega
    have hne0 : (3 : Fin 4).val * w + i ≠ 0 := by change 3 * w + i ≠ 0; omega
    simp only [blockOf_getLsbD, hi, ↓reduceIte, basisVec_getLsbD (4 * w) 0 _ hlt,
      BitVec.getLsbD_zero, decide_eq_false_iff_not]
    exact hne0
  have hw1 : wordWeight (basisVec (4 * w) 0) = 1 := by
    unfold wordWeight
    simp [hb0, hb1, hb2, hb3]
  omega

/-- Embed a `(3 * w)`-bit vector into `(4 * w)` bits on the three ordered blocks `(c0, c1, c2)`,
    setting the unique omitted block to `0#w`. -/
def embed3 {w : Nat} (c0 c1 c2 : Fin 4) (v : BitVec (3 * w)) : BitVec (4 * w) :=
  ofBits (4 * w) (fun idx =>
    let b := idx / w
    let o := idx % w
    if b = c0.val then v.getLsbD o
    else if b = c1.val then v.getLsbD (w + o)
    else if b = c2.val then v.getLsbD (2 * w + o)
    else false)

theorem dotGF2_concat3 {w : Nat} (a0 a1 a2 b0 b1 b2 : BitVec w) :
    dotGF2 (concat3 a0 a1 a2) (concat3 b0 b1 b2) =
      (dotGF2 a0 b0 ^^ dotGF2 a1 b1 ^^ dotGF2 a2 b2) := by
  simp only [dotGF2]
  let m : Nat := (concat3 a0 a1 a2 &&& concat3 b0 b1 b2).toNat
  have s3 : parityBits (3 * w) m =
      (parityBits (2 * w) m ^^ parityBits w (ofBits w (fun i => m.testBit (2 * w + i))).toNat) := by
    rw [show 3 * w = 2 * w + w by omega, parityBits_split]
  have s2 : parityBits (2 * w) m =
      (parityBits w m ^^ parityBits w (ofBits w (fun i => m.testBit (w + i))).toNat) := by
    rw [show 2 * w = w + w by omega, parityBits_split]
  change parityBits (3 * w) m = _
  rw [s3, s2]
  have ha : parityBits w m = parityBits w (a0 &&& b0).toNat := by
    apply parityBits_congr
    intro i hi
    have hi3 : i < 3 * w := by omega
    show (concat3 a0 a1 a2 &&& concat3 b0 b1 b2).toNat.testBit i = (a0 &&& b0).toNat.testBit i
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, concat3_getLsbD, concat3_getLsbD]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and]
    simp only [hi3, hi, ↓reduceIte]
  have hb : parityBits w (ofBits w (fun i => m.testBit (w + i))).toNat =
      parityBits w (a1 &&& b1).toNat := by
    apply parityBits_congr
    intro i hi
    have hi3 : w + i < 3 * w := by omega
    have hge : ¬(w + i < w) := by omega
    have hlt2 : w + i < 2 * w := by omega
    have hsub : w + i - w = i := by omega
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    show (if i < w then (concat3 a0 a1 a2 &&& concat3 b0 b1 b2).toNat.testBit (w + i) else false) =
      (a1 &&& b1).toNat.testBit i
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, concat3_getLsbD, concat3_getLsbD]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and]
    simp only [hi, hi3, hge, hlt2, hsub, ↓reduceIte]
  have hc : parityBits w (ofBits w (fun i => m.testBit (2 * w + i))).toNat =
      parityBits w (a2 &&& b2).toNat := by
    apply parityBits_congr
    intro i hi
    have hi3 : 2 * w + i < 3 * w := by omega
    have hge1 : ¬(2 * w + i < w) := by omega
    have hge2 : ¬(2 * w + i < 2 * w) := by omega
    have hsub : 2 * w + i - 2 * w = i := by omega
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    show (if i < w then (concat3 a0 a1 a2 &&& concat3 b0 b1 b2).toNat.testBit (2 * w + i) else false) =
      (a2 &&& b2).toNat.testBit i
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, concat3_getLsbD, concat3_getLsbD]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and]
    simp only [hi, hi3, hge1, hge2, hsub, ↓reduceIte]
  rw [ha, hb, hc]

/-- Every `3 × 3` block submatrix of any matrix with branch number ≥ 5 is automatically injective. -/
theorem submatrix3_injective_of_branch5 {w : Nat} (M : List (BitVec (4 * w)))
    (hbn : ∀ x : BitVec (4 * w), x ≠ 0#(4 * w) →
      wordWeight x + wordWeight (matVecMul (4 * w) M x) ≥ 5)
    (r0 r1 r2 c0 c1 c2 : Fin 4)
    (hr01 : r0 < r1) (hr12 : r1 < r2) (hc01 : c0 < c1) (hc12 : c1 < c2) :
    ∀ v : BitVec (3 * w), matVecMul (3 * w) (submatrix3 M r0 r1 r2 c0 c1 c2) v = 0#(3 * w) →
      v = 0#(3 * w) := by
  intro v hv
  let v0 : BitVec w := ofBits w (fun i => v.getLsbD i)
  let v1 : BitVec w := ofBits w (fun i => v.getLsbD (w + i))
  let v2 : BitVec w := ofBits w (fun i => v.getLsbD (2 * w + i))
  have hv_cat : v = concat3 v0 v1 v2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [concat3_getLsbD, hi, ↓reduceIte]
    by_cases h1 : i < w
    · simp only [h1, ↓reduceIte, v0, ofBits_getLsbD]
    · by_cases h2 : i < 2 * w
      · have hj : i - w < w := by omega
        have heq : w + (i - w) = i := by omega
        simp only [h1, h2, ↓reduceIte, v1, ofBits_getLsbD, hj, heq]
      · have hj : i - 2 * w < w := by omega
        have heq : 2 * w + (i - 2 * w) = i := by omega
        simp only [h1, h2, ↓reduceIte, v2, ofBits_getLsbD, hj, heq]
  let x := embed3 c0 c1 c2 v
  have hblk : ∀ b : Fin 4, blockOf x b =
      if b = c0 then v0 else if b = c1 then v1 else if b = c2 then v2 else 0#w := by
    intro b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : b.val * w + i < 4 * w := fin4_mul_add_lt b hi
    have hdiv : (b.val * w + i) / w = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < w), Nat.div_eq_of_lt hi, Nat.add_zero]
    have hmod : (b.val * w + i) % w = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simp only [blockOf_getLsbD, hi, ↓reduceIte, x, embed3, ofBits_getLsbD, hbi, hdiv, hmod]
    by_cases e0 : b = c0
    · subst e0; simp only [↓reduceIte, v0, ofBits_getLsbD, hi]
    · have e0' : b.val ≠ c0.val := fun h => e0 (Fin.ext h)
      by_cases e1 : b = c1
      · subst e1; simp only [e0, e0', ↓reduceIte, v1, ofBits_getLsbD, hi]
      · have e1' : b.val ≠ c1.val := fun h => e1 (Fin.ext h)
        by_cases e2 : b = c2
        · subst e2; simp only [e0, e0', e1, e1', ↓reduceIte, v2, ofBits_getLsbD, hi]
        · have e2' : b.val ≠ c2.val := fun h => e2 (Fin.ext h)
          simp only [e0, e0', e1, e1', e2, e2', ↓reduceIte, BitVec.getLsbD_zero]
  have hwx : wordWeight x ≤ 3 := by
    have hex : ∃ m : Fin 4, m ≠ c0 ∧ m ≠ c1 ∧ m ≠ c2 := by
      rcases fin4_eq c0 with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq c1 with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq c2 with rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; exact absurd hc01 (by decide))
        | (exfalso; exact absurd hc12 (by decide))
        | exact ⟨3, by decide, by decide, by decide⟩
        | exact ⟨2, by decide, by decide, by decide⟩
        | exact ⟨1, by decide, by decide, by decide⟩
        | exact ⟨0, by decide, by decide, by decide⟩
    obtain ⟨m, hm0, hm1, hm2⟩ := hex
    have hzm : blockOf x m = 0#w := by simp [hblk m, hm0, hm1, hm2]
    unfold wordWeight
    rcases fin4_eq m with rfl | rfl | rfl | rfl <;>
      (simp only [hzm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> split <;> omega)
  have hdot : ∀ row : BitVec (4 * w),
      dotGF2 row x = dotGF2 (concat3 (blockOf row c0) (blockOf row c1) (blockOf row c2)) v := by
    intro row
    rw [hv_cat, dotGF2_concat3, dotGF2_four_blocks]
    have hb0 := hblk 0; have hb1 := hblk 1; have hb2 := hblk 2; have hb3 := hblk 3
    rcases fin4_eq c0 with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq c1 with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq c2 with rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; exact absurd hc01 (by decide))
      | (exfalso; exact absurd hc12 (by decide))
      | (simp only [hb0, hb1, hb2, hb3, ↓reduceIte, dotGF2_zero_right, Bool.xor_false,
           Bool.false_xor, (by decide : (0 : Fin 4) ≠ 1), (by decide : (0 : Fin 4) ≠ 2),
           (by decide : (0 : Fin 4) ≠ 3), (by decide : (1 : Fin 4) ≠ 0),
           (by decide : (1 : Fin 4) ≠ 2), (by decide : (1 : Fin 4) ≠ 3),
           (by decide : (2 : Fin 4) ≠ 0), (by decide : (2 : Fin 4) ≠ 1),
           (by decide : (2 : Fin 4) ≠ 3), (by decide : (3 : Fin 4) ≠ 0),
           (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)])
  have hy_zero : ∀ r : Fin 4, (r = r0 ∨ r = r1 ∨ r = r2) →
      blockOf (matVecMul (4 * w) M x) r = 0#w := by
    intro r hr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hri : r.val * w + i < 4 * w := fin4_mul_add_lt r hi
    simp only [blockOf_getLsbD, matVecMul_getLsbD, hi, hri, ↓reduceIte, BitVec.getLsbD_zero]
    rw [hdot]
    rcases hr with rfl | rfl | rfl
    · have h0 := congrArg (·.getLsbD i) hv
      have hi3 : i < 3 * w := by omega
      simp only [matVecMul_getLsbD, submatrix3_getD, hi3, hi, ↓reduceIte,
        BitVec.getLsbD_zero] at h0
      exact h0
    · have h0 := congrArg (·.getLsbD (w + i)) hv
      have hi3 : w + i < 3 * w := by omega
      have hge : ¬(w + i < w) := by omega
      have hlt2 : w + i < 2 * w := by omega
      have hsub : w + i - w = i := by omega
      simp only [matVecMul_getLsbD, submatrix3_getD, hi3, hge, hlt2, hsub, ↓reduceIte,
        BitVec.getLsbD_zero] at h0
      exact h0
    · have h0 := congrArg (·.getLsbD (2 * w + i)) hv
      have hi3 : 2 * w + i < 3 * w := by omega
      have hge1 : ¬(2 * w + i < w) := by omega
      have hge2 : ¬(2 * w + i < 2 * w) := by omega
      have hsub : 2 * w + i - 2 * w = i := by omega
      simp only [matVecMul_getLsbD, submatrix3_getD, hi3, hge1, hge2, hsub, ↓reduceIte,
        BitVec.getLsbD_zero] at h0
      exact h0
  have hwy : wordWeight (matVecMul (4 * w) M x) ≤ 1 := by
    have hz0 := hy_zero r0 (Or.inl rfl)
    have hz1 := hy_zero r1 (Or.inr (Or.inl rfl))
    have hz2 := hy_zero r2 (Or.inr (Or.inr rfl))
    unfold wordWeight
    rcases fin4_eq r0 with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq r1 with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq r2 with rfl | rfl | rfl | rfl <;>
      first
      | (exfalso; exact absurd hr01 (by decide))
      | (exfalso; exact absurd hr12 (by decide))
      | (simp only [hz0, hz1, hz2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; split <;> omega)
  have hx0 : x = 0#(4 * w) := by
    by_cases hx : x = 0#(4 * w)
    · exact hx
    · exfalso
      have h5 := hbn x hx
      omega
  have ⟨hb0, hb1, hb2, hb3⟩ := (eq_zero_iff_blocks_zero x).mp hx0
  have hget : ∀ b : Fin 4, blockOf x b = 0#w := fun b => by
    rcases fin4_eq b with rfl | rfl | rfl | rfl <;> assumption
  have hv0 : v0 = 0#w := by
    have h := hblk c0
    simp only [↓reduceIte] at h
    rw [← h]; exact hget c0
  have hv1 : v1 = 0#w := by
    have hne : c1 ≠ c0 := Fin.ne_of_gt hc01
    have h := hblk c1
    simp only [hne, ↓reduceIte] at h
    rw [← h]; exact hget c1
  have hv2 : v2 = 0#w := by
    have hne0 : c2 ≠ c0 := by intro heq; subst heq; omega
    have hne1 : c2 ≠ c1 := Fin.ne_of_gt hc12
    have h := hblk c2
    simp only [hne0, hne1, ↓reduceIte] at h
    rw [← h]; exact hget c2
  rw [hv_cat, hv0, hv1, hv2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [concat3_getLsbD, hi, ↓reduceIte, BitVec.getLsbD_zero]
  split <;> try rfl
  split <;> rfl

/-- Full MDS specification: all 69 square block submatrices (`16` of size `1×1`,
    `36` of size `2×2`, `16` of size `3×3`, and `1` of size `4×4`) are injective over GF(2). -/
def FullMDS {w : Nat} (M : List (BitVec (4 * w))) : Prop :=
  (∀ r c : Fin 4, ∀ v : BitVec w, matVecMul w (submatrix1 M r c) v = 0#w → v = 0#w) ∧
  (∀ r0 r1 c0 c1 : Fin 4, r0 < r1 → c0 < c1 → ∀ v : BitVec (2 * w),
    matVecMul (2 * w) (submatrix2 M r0 r1 c0 c1) v = 0#(2 * w) → v = 0#(2 * w)) ∧
  (∀ r0 r1 r2 c0 c1 c2 : Fin 4, r0 < r1 → r1 < r2 → c0 < c1 → c1 < c2 →
    ∀ v : BitVec (3 * w), matVecMul (3 * w) (submatrix3 M r0 r1 r2 c0 c1 c2) v = 0#(3 * w) →
      v = 0#(3 * w)) ∧
  (∀ v : BitVec (4 * w), matVecMul (4 * w) M v = 0#(4 * w) → v = 0#(4 * w))

/-- Soundness of `checkMDSCert` for `FullMDS` (all 69/69 square block submatrices injective). -/
theorem fullMDS_of_cert {w : Nat} (M : List (BitVec (4 * w)))
    (inv1 : Fin 4 → Fin 4 → List (BitVec w))
    (inv2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (BitVec (2 * w)))
    (hcert : checkMDSCert M inv1 inv2 = true) :
    FullMDS M := by
  have hbn := diff_branch_number_of_cert M inv1 inv2 hcert
  unfold checkMDSCert checkInv1 checkInv2Row at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨hsq, h1cert⟩, h2cert⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c
    exact injective_of_left_inv (submatrix1 M r c) (inv1 r c)
      (h1cert r (mem_fin4_list r) c (mem_fin4_list c)).1
  · intro r0 r1 c0 c1 hr hc
    exact injective_of_left_inv (submatrix2 M r0 r1 c0 c1) (inv2 r0 r1 c0 c1)
      (h2cert (r0, r1) (mem_pairs2_of_lt r0 r1 hr) (c0, c1) (mem_pairs2_of_lt c0 c1 hc)).1
  · intro r0 r1 r2 c0 c1 c2 hr01 hr12 hc01 hc12
    exact submatrix3_injective_of_branch5 M hbn r0 r1 r2 c0 c1 c2 hr01 hr12 hc01 hc12
  · exact injective_of_left_inv M M hsq

end InvolutoryMDS
