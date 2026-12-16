import InvolutoryMDS.Core

/-!
# Linear Algebra and Circuit Soundness over GF(2)

This module proves, in pure Lean 4.37.0 kernel logic with zero external
dependencies:
1. Bilinearity of `dotGF2` and linearity/associativity of `matVecMul` and `matMul`.
2. Adjointness of `transposeMat` (`⟨u, M x⟩ = ⟨M^T u, x⟩`).
3. Exact symbolic soundness:
   - `evalGxor c x = matVecMul n (gxorMatrix c) x` for all `x : BitVec n`.
   - `evalSxor c x = matVecMul n (sxorMatrix c) x` for all `x : BitVec n`.
4. Immediate structural linearity and kernel-checkable involutivity theorems
   directly on `evalGxor` and `evalSxor`.
-/

namespace InvolutoryMDS

/-! ## 1. Bit-Level Helpers, Parity, and `dotGF2` Lemmas -/

theorem testBit_toNat_eq_getLsbD {n : Nat} (x : BitVec n) (i : Nat) :
    x.toNat.testBit i = x.getLsbD i := rfl

theorem testBit_one_ne_zero (k : Nat) (hk : k ≠ 0) : (1 : Nat).testBit k = false := by
  cases k with
  | zero => contradiction
  | succ k => simp [Nat.testBit_succ]

theorem parityBits_zero (k : Nat) : parityBits k 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [parityBits, ih]

theorem parityBits_congr (k a b : Nat) (h : ∀ i, i < k → a.testBit i = b.testBit i) :
    parityBits k a = parityBits k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityBits]
    rw [h k (Nat.lt_succ_self k)]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem parityBits_xor (k a b : Nat) :
    parityBits k (a ^^^ b) = (parityBits k a ^^ parityBits k b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityBits, Nat.testBit_xor, ih]
    cases a.testBit k <;> cases b.testBit k <;>
      cases parityBits k a <;> cases parityBits k b <;> rfl

theorem parityBits_and_xor_right (k a b c : Nat) :
    parityBits k (a &&& (b ^^^ c)) =
      (parityBits k (a &&& b) ^^ parityBits k (a &&& c)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityBits, Nat.testBit_and, Nat.testBit_xor, ih]
    cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;>
      cases parityBits k (a &&& b) <;> cases parityBits k (a &&& c) <;> rfl

theorem parityBits_and_xor_left (k a b c : Nat) :
    parityBits k ((a ^^^ b) &&& c) =
      (parityBits k (a &&& c) ^^ parityBits k (b &&& c)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityBits, Nat.testBit_and, Nat.testBit_xor, ih]
    cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;>
      cases parityBits k (a &&& c) <;> cases parityBits k (b &&& c) <;> rfl

theorem parityBits_of_all_false (k m : Nat) (h : ∀ i, i < k → m.testBit i = false) :
    parityBits k m = false := by
  rw [parityBits_congr k m 0 (fun i hi => by simp [h i hi])]
  exact parityBits_zero k

theorem parityBits_single (k idx m : Nat) (hidx : idx < k)
    (hother : ∀ i, i < k → i ≠ idx → m.testBit i = false) :
    parityBits k m = m.testBit idx := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [parityBits]
    by_cases hk : idx = k
    · subst hk
      have hrest : parityBits idx m = false :=
        parityBits_of_all_false idx m (fun i hi => hother i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [hrest, Bool.xor_false]
    · have hlt : idx < k := by omega
      have htop : m.testBit k = false :=
        hother k (Nat.lt_succ_self k) (Ne.symm hk)
      rw [htop, Bool.false_xor]
      exact ih hlt (fun i hi hne => hother i (Nat.lt_succ_of_lt hi) hne)

theorem dotGF2_zero_left {n : Nat} (b : BitVec n) : dotGF2 0#n b = false := by
  simp [dotGF2, parityBits_zero]

theorem dotGF2_zero_right {n : Nat} (a : BitVec n) : dotGF2 a 0#n = false := by
  simp [dotGF2, parityBits_zero]

theorem dotGF2_comm {n : Nat} (a b : BitVec n) : dotGF2 a b = dotGF2 b a := by
  simp only [dotGF2]
  rw [BitVec.and_comm]

theorem dotGF2_xor_right {n : Nat} (a b c : BitVec n) :
    dotGF2 a (b ^^^ c) = (dotGF2 a b ^^ dotGF2 a c) := by
  simp only [dotGF2, BitVec.toNat_and, BitVec.toNat_xor]
  exact parityBits_and_xor_right n a.toNat b.toNat c.toNat

theorem dotGF2_xor_left {n : Nat} (a b c : BitVec n) :
    dotGF2 (a ^^^ b) c = (dotGF2 a c ^^ dotGF2 b c) := by
  simp only [dotGF2, BitVec.toNat_and, BitVec.toNat_xor]
  exact parityBits_and_xor_left n a.toNat b.toNat c.toNat

theorem basisVec_getLsbD (n i j : Nat) (hi : i < n) :
    (basisVec n i).getLsbD j = decide (j = i) := by
  simp only [basisVec, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft]
  by_cases hj : j < n
  · simp only [hj, decide_true, Bool.true_and]
    by_cases hji : j = i
    · subst hji; simp
    · have hdec : (decide (j = i)) = false := by simp [hji]
      rw [hdec]
      by_cases hle : i ≤ j
      · have hgt : j - i ≠ 0 := by omega
        simp only [hle, decide_true, Bool.true_and]
        exact testBit_one_ne_zero (j - i) hgt
      · simp [hle]
  · have hne : j ≠ i := by omega
    simp [hj, hne]

theorem dotGF2_basisVec {n i : Nat} (hi : i < n) (x : BitVec n) :
    dotGF2 (basisVec n i) x = x.getLsbD i := by
  simp only [dotGF2]
  have h1 : parityBits n (basisVec n i &&& x).toNat =
      (basisVec n i &&& x).toNat.testBit i := by
    apply parityBits_single n i _ hi
    intro j hj hne
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, basisVec_getLsbD n i j hi]
    simp [hne]
  rw [h1, testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, basisVec_getLsbD n i i hi]
  simp

/-! ## 2. `ofBits`, `matVecMul`, `matMul`, and `transposeMat` -/

theorem ofBitsAux_testBit (f : Nat → Bool) (k i : Nat) :
    (ofBitsAux f k).testBit i = if i < k then f i else false := by
  induction k with
  | zero => simp [ofBitsAux]
  | succ k ih =>
    simp only [ofBitsAux, Nat.testBit_or, ih]
    by_cases hik : i = k
    · subst hik
      have hlt : ¬(i < i) := Nat.lt_irrefl i
      simp only [hlt, ↓reduceIte, Nat.lt_succ_self, Bool.false_or]
      cases hfi : f i <;> simp [Nat.testBit_shiftLeft]
    · have hne : (if f k then 1 <<< k else 0).testBit i = false := by
        cases f k
        · simp
        · simp only [↓reduceIte, Nat.testBit_shiftLeft]
          by_cases hle : k ≤ i
          · have hgt : i - k ≠ 0 := by omega
            simp only [hle, decide_true, Bool.true_and]
            exact testBit_one_ne_zero (i - k) hgt
          · simp [hle]
      rw [hne, Bool.or_false]
      by_cases hlt : i < k
      · have hlt2 : i < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt2]
      · have hlt2 : ¬(i < k + 1) := by omega
        simp [hlt, hlt2]

theorem ofBits_getLsbD (n : Nat) (f : Nat → Bool) (i : Nat) :
    (ofBits n f).getLsbD i = if i < n then f i else false := by
  simp only [ofBits, BitVec.getLsbD_ofNat, ofBitsAux_testBit]
  by_cases hi : i < n <;> simp [hi]

theorem matVecMul_getLsbD {n : Nat} (m : Nat) (M : List (BitVec n)) (x : BitVec n) (i : Nat) :
    (matVecMul m M x).getLsbD i = if i < m then dotGF2 (M.getD i 0#n) x else false :=
  ofBits_getLsbD m _ i

theorem matVecMul_xor {n : Nat} (m : Nat) (M : List (BitVec n)) (x y : BitVec n) :
    matVecMul m M (x ^^^ y) = matVecMul m M x ^^^ matVecMul m M y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, matVecMul_getLsbD, hi, ↓reduceIte, dotGF2_xor_right]

theorem matVecMul_zero {n : Nat} (m : Nat) (M : List (BitVec n)) :
    matVecMul m M 0#n = 0#m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_zero, matVecMul_getLsbD, hi, ↓reduceIte, dotGF2_zero_right]

theorem idMat_getD (n i : Nat) :
    (idMat n).getD i 0#n = if i < n then basisVec n i else 0#n := by
  simp only [idMat, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

theorem matVecMul_idMat (n : Nat) (x : BitVec n) :
    matVecMul n (idMat n) x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [matVecMul_getLsbD, idMat_getD, hi, ↓reduceIte, dotGF2_basisVec]

theorem dotGF2_rowVecXorAux {k n : Nat} (j : Nat) (hj : j ≤ k) (a : BitVec k)
    (B : List (BitVec n)) (acc : BitVec n) (x : BitVec n) :
    dotGF2 (rowVecXorAux j a B acc) x =
      (dotGF2 acc x ^^ parityBits j (a &&& matVecMul k B x).toNat) := by
  induction j generalizing acc with
  | zero =>
    simp [rowVecXorAux, parityBits]
  | succ j ih =>
    simp only [rowVecXorAux, parityBits]
    rw [ih (Nat.le_of_succ_le hj)]
    have hjlt : j < k := hj
    have hbit : (a &&& matVecMul k B x).toNat.testBit j =
        (a.getLsbD j && dotGF2 (B.getD j 0#n) x) := by
      rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, matVecMul_getLsbD]
      simp only [hjlt, ↓reduceIte]
    rw [hbit]
    by_cases ha : a.getLsbD j = true
    · simp only [ha, ↓reduceIte, Bool.true_and, dotGF2_xor_left]
      cases dotGF2 acc x <;> cases dotGF2 (B.getD j 0#n) x <;>
        cases parityBits j (a &&& matVecMul k B x).toNat <;> rfl
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]

theorem dotGF2_rowVecXor {k n : Nat} (a : BitVec k) (B : List (BitVec n)) (x : BitVec n) :
    dotGF2 (rowVecXor a B) x = dotGF2 a (matVecMul k B x) := by
  unfold rowVecXor
  rw [dotGF2_rowVecXorAux k (Nat.le_refl k) a B 0#n x, dotGF2_zero_left, Bool.false_xor]
  rfl

theorem matMul_getD {k n : Nat} (A : List (BitVec k)) (B : List (BitVec n)) (i : Nat) :
    (matMul A B).getD i 0#n = rowVecXor (A.getD i 0#k) B := by
  simp only [matMul, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : A[i]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    suffices ∀ j acc, rowVecXorAux j 0#k B acc = acc by
      exact (this k 0#n).symm
    intro j
    induction j with
    | zero => intro acc; rfl
    | succ j ih =>
      intro acc
      simp [rowVecXorAux, ih]
  | some r =>
    simp

theorem matVecMul_matMul {k n : Nat} (m : Nat) (A : List (BitVec k)) (B : List (BitVec n))
    (x : BitVec n) :
    matVecMul m (matMul A B) x = matVecMul m A (matVecMul k B x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [matVecMul_getLsbD, matMul_getD, hi, ↓reduceIte, dotGF2_rowVecXor]

/-- Bilinear double-sum swap over GF(2): proves `⟨u, M x⟩ = ⟨M^T u, x⟩`. -/
theorem parityBits_double_swap (m n : Nat) (f : Nat → Nat → Bool) :
    parityBits m (ofBits m (fun i => parityBits n (ofBits n (fun j => f i j)).toNat)).toNat =
    parityBits n (ofBits n (fun j => parityBits m (ofBits m (fun i => f i j)).toNat)).toNat := by
  suffices h : ∀ a b, a ≤ m → b ≤ n →
      parityBits a (ofBits m (fun i => parityBits b (ofBits n (fun j => f i j)).toNat)).toNat =
      parityBits b (ofBits n (fun j => parityBits a (ofBits m (fun i => f i j)).toNat)).toNat by
    exact h m n (Nat.le_refl m) (Nat.le_refl n)
  intro a
  induction a with
  | zero =>
    intro b _ hbn
    simp only [parityBits]
    symm
    apply parityBits_of_all_false
    intro j hj
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    have hjlt : j < n := Nat.lt_of_lt_of_le hj hbn
    simp only [hjlt, ↓reduceIte]
  | succ a iha =>
    intro b ham hbn
    have ha_lt : a < m := ham
    have ha_le : a ≤ m := Nat.le_of_succ_le ham
    simp only [parityBits]
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    simp only [ha_lt, ↓reduceIte]
    rw [iha b ha_le hbn]
    clear iha
    induction b with
    | zero => rfl
    | succ b ihb =>
      have hb_lt : b < n := hbn
      have hb_le : b ≤ n := Nat.le_of_succ_le hbn
      simp only [parityBits]
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      simp only [hb_lt, ↓reduceIte]
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      simp only [ha_lt, ↓reduceIte]
      rw [← ihb hb_le]
      cases f a b <;>
        cases parityBits b (ofBits n (fun j => f a j)).toNat <;>
        cases parityBits a (ofBits m (fun i => f i b)).toNat <;>
        cases parityBits b (ofBits n (fun j => parityBits a (ofBits m (fun i => f i j)).toNat)).toNat <;>
        rfl

theorem transposeMat_getD {n : Nat} (m : Nat) (M : List (BitVec n)) (j : Nat) :
    (transposeMat m M).getD j 0#m =
      if j < n then ofBits m (fun i => (M.getD i 0#n).getLsbD j) else 0#m := by
  simp only [transposeMat, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

/-- Exact adjoint property: `⟨u, M x⟩ = ⟨M^T u, x⟩` over GF(2). -/
theorem dotGF2_transpose {n : Nat} (m : Nat) (M : List (BitVec n))
    (u : BitVec m) (x : BitVec n) :
    dotGF2 u (matVecMul m M x) = dotGF2 (matVecMul n (transposeMat m M) u) x := by
  let f : Nat → Nat → Bool := fun i j => u.getLsbD i && (M.getD i 0#n).getLsbD j && x.getLsbD j
  have hlhs : dotGF2 u (matVecMul m M x) =
      parityBits m (ofBits m (fun i => parityBits n (ofBits n (fun j => f i j)).toNat)).toNat := by
    simp only [dotGF2]
    apply parityBits_congr
    intro i hi
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, matVecMul_getLsbD]
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    simp only [hi, ↓reduceIte, dotGF2]
    cases hu : u.getLsbD i
    · simp only [Bool.false_and]
      symm
      apply parityBits_of_all_false
      intro j hj
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      simp only [hj, ↓reduceIte, f, hu, Bool.false_and]
    · simp only [Bool.true_and]
      apply parityBits_congr
      intro j hj
      rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and]
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      simp only [hj, ↓reduceIte, f, hu, Bool.true_and]
  have hrhs : dotGF2 (matVecMul n (transposeMat m M) u) x =
      parityBits n (ofBits n (fun j => parityBits m (ofBits m (fun i => f i j)).toNat)).toNat := by
    simp only [dotGF2]
    apply parityBits_congr
    intro j hj
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, matVecMul_getLsbD]
    rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
    simp only [hj, ↓reduceIte, dotGF2, transposeMat_getD]
    cases hx : x.getLsbD j
    · simp only [Bool.and_false]
      symm
      apply parityBits_of_all_false
      intro i hi
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      simp only [hi, ↓reduceIte, f, hx, Bool.and_false]
    · simp only [Bool.and_true]
      apply parityBits_congr
      intro i hi
      rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_and, ofBits_getLsbD]
      rw [testBit_toNat_eq_getLsbD, ofBits_getLsbD]
      simp only [hi, ↓reduceIte, f, hx, Bool.and_true]
      rw [Bool.and_comm]
  rw [hlhs, hrhs]
  exact parityBits_double_swap m n f

/-! ## 3. Exact Symbolic Soundness of `g-XOR` and `s-XOR` Circuits -/

private theorem listAt_eq_getD {α : Type} (l : List α) (k : Nat) (d : α) :
    listAt l k d = l.getD k d := by
  induction l generalizing k with
  | nil => simp [listAt]
  | cons x xs ih =>
    cases k with
    | zero => simp [listAt]
    | succ k => simp [listAt, ih]

private theorem getRev_cons {α : Type} (len : Nat) (rev : List α) (v d : α) (i : Nat) :
    getRev (len + 1) (v :: rev) i d =
      if i = len then v else getRev len rev i d := by
  unfold getRev
  simp only [listAt_eq_getD]
  by_cases hik : i = len
  · subst hik
    have hlt : i < i + 1 := Nat.lt_succ_self i
    simp [hlt]
  · by_cases hlt : i < len
    · have hlt1 : i < len + 1 := Nat.lt_succ_of_lt hlt
      have hsub : len - i = (len - 1 - i) + 1 := by omega
      simp [hik, hlt, hlt1, hsub]
    · have hlt1 : ¬(i < len + 1) := by omega
      simp [hik, hlt, hlt1]

private theorem getRev_reverse {α : Type} (len : Nat) (l : List α) (hlen : l.length = len)
    (d : α) (i : Nat) :
    getRev len l.reverse i d = l.getD i d := by
  subst hlen
  unfold getRev
  simp only [listAt_eq_getD]
  by_cases hi : i < l.length
  · have hlt : l.length - 1 - i < l.length := by omega
    have hidx : l.length - 1 - (l.length - 1 - i) = i := by omega
    simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_reverse hlt, hidx]
  · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]

theorem execGxorGates_sound {n : Nat} (x : BitVec n) (gs : List GxorGate)
    (len : Nat) (revWires : List Bool) (revMasks : List (BitVec n))
    (hinv : ∀ i, getRev len revWires i false = dotGF2 (getRev len revMasks i 0#n) x) :
    ∀ i, getRev (len + gs.length) (execGxorGates len revWires gs) i false =
      dotGF2 (getRev (len + gs.length) (execGxorMasks len revMasks gs) i 0#n) x := by
  induction gs generalizing len revWires revMasks with
  | nil =>
    simpa [execGxorGates, execGxorMasks] using hinv
  | cons g gs ih =>
    simp only [execGxorGates, execGxorMasks, List.length_cons]
    have hadd : len + (gs.length + 1) = (len + 1) + gs.length := by omega
    rw [hadd]
    apply ih (len + 1)
    intro i
    rw [getRev_cons, getRev_cons]
    by_cases heq : i = len
    · simp only [heq, ↓reduceIte, dotGF2_xor_left, hinv g.lhs, hinv g.rhs]
    · simp only [heq, ↓reduceIte, hinv i]

/-- Exact equivalence between Boolean gate execution `evalGxor` and matrix-vector product. -/
theorem evalGxor_eq_matVecMul {n : Nat} (c : GxorCircuit n) (x : BitVec n) :
    evalGxor c x = matVecMul n (gxorMatrix c) x := by
  have hinit_inv : ∀ i,
      getRev n (List.ofFn (fun j : Fin n => x.getLsbD j.val)).reverse i false =
        dotGF2 (getRev n (idMat n).reverse i 0#n) x := by
    intro i
    rw [getRev_reverse n _ (by simp), getRev_reverse n _ (by simp [idMat]), idMat_getD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte, ↓reduceIte, Option.getD_some, dotGF2_basisVec]
    · simp only [hi, ↓reduceDIte, ↓reduceIte, Option.getD_none, dotGF2_zero_left]
  have hsound := execGxorGates_sound x c.gates n _ _ hinit_inv
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalGxor, matVecMul_getLsbD, ofBits_getLsbD, hi, ↓reduceIte, gxorMatrix,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, ↓reduceDIte, Option.getD_some]
  exact hsound (c.outs.getD i 0)

/-- Structural linearity of any `g-XOR` circuit directly on `BitVec n`. -/
theorem evalGxor_linear {n : Nat} (c : GxorCircuit n) (x y : BitVec n) :
    evalGxor c (x ^^^ y) = evalGxor c x ^^^ evalGxor c y := by
  rw [evalGxor_eq_matVecMul, evalGxor_eq_matVecMul, evalGxor_eq_matVecMul]
  exact matVecMul_xor n (gxorMatrix c) x y

/-- Exact involutivity of a `g-XOR` circuit from kernel verification of `M * M = I`. -/
theorem evalGxor_involutive {n : Nat} (c : GxorCircuit n) (M : List (BitVec n))
    (hmat : gxorMatrix c = M) (hsq : matMul M M = idMat n) :
    ∀ x : BitVec n, evalGxor c (evalGxor c x) = x := by
  intro x
  rw [evalGxor_eq_matVecMul, evalGxor_eq_matVecMul, hmat, ← matVecMul_matMul, hsq, matVecMul_idMat]

private theorem getD_set {α : Type} (l : List α) (k : Nat) (v d : α) (i : Nat) :
    (l.set k v).getD i d =
      if i = k ∧ k < l.length then v else l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hik : i = k
  · subst hik
    by_cases hk : i < l.length
    · simp [hk]
    · simp [hk]
  · have hki : k ≠ i := Ne.symm hik
    simp [hik, hki]

theorem execSxorGates_sound {n : Nat} (x : BitVec n) (gs : List SxorGate)
    (regs : List Bool) (masks : List (BitVec n))
    (hlen : regs.length = masks.length)
    (hinv : ∀ i, regs.getD i false = dotGF2 (masks.getD i 0#n) x) :
    (execSxorGates regs gs).length = (execSxorMasks masks gs).length ∧
    ∀ i, (execSxorGates regs gs).getD i false =
      dotGF2 ((execSxorMasks masks gs).getD i 0#n) x := by
  induction gs generalizing regs masks with
  | nil =>
    exact ⟨hlen, hinv⟩
  | cons g gs ih =>
    simp only [execSxorGates, execSxorMasks]
    apply ih
    · simp [hlen]
    · intro i
      rw [getD_set, getD_set, hlen]
      split
      · rw [dotGF2_xor_left, hinv g.dst, hinv g.src]
      · exact hinv i

/-- Exact equivalence between strict in-place `s-XOR` register execution and matrix-vector product. -/
theorem evalSxor_eq_matVecMul {n : Nat} (c : SxorCircuit n) (x : BitVec n) :
    evalSxor c x = matVecMul n (sxorMatrix c) x := by
  have hinit_len : (List.ofFn (fun i : Fin n => x.getLsbD i.val)).length = (idMat n).length := by
    simp [idMat]
  have hinit_inv : ∀ i, (List.ofFn (fun j : Fin n => x.getLsbD j.val)).getD i false =
      dotGF2 ((idMat n).getD i 0#n) x := by
    intro i
    rw [idMat_getD]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte, ↓reduceIte, Option.getD_some, dotGF2_basisVec]
    · simp only [hi, ↓reduceDIte, ↓reduceIte, Option.getD_none, dotGF2_zero_left]
  have hsound := (execSxorGates_sound x c.gates _ _ hinit_len hinit_inv).2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalSxor, matVecMul_getLsbD, ofBits_getLsbD, hi, ↓reduceIte, sxorMatrix,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, ↓reduceDIte, Option.getD_some]
  exact hsound (c.perm.getD i 0)

/-- Structural linearity of any strict in-place `s-XOR` circuit directly on `BitVec n`. -/
theorem evalSxor_linear {n : Nat} (c : SxorCircuit n) (x y : BitVec n) :
    evalSxor c (x ^^^ y) = evalSxor c x ^^^ evalSxor c y := by
  rw [evalSxor_eq_matVecMul, evalSxor_eq_matVecMul, evalSxor_eq_matVecMul]
  exact matVecMul_xor n (sxorMatrix c) x y

/-- Exact involutivity of a strict in-place `s-XOR` circuit from kernel verification of `M * M = I`. -/
theorem evalSxor_involutive {n : Nat} (c : SxorCircuit n) (M : List (BitVec n))
    (hmat : sxorMatrix c = M) (hsq : matMul M M = idMat n) :
    ∀ x : BitVec n, evalSxor c (evalSxor c x) = x := by
  intro x
  rw [evalSxor_eq_matVecMul, evalSxor_eq_matVecMul, hmat, ← matVecMul_matMul, hsq, matVecMul_idMat]

end InvolutoryMDS
