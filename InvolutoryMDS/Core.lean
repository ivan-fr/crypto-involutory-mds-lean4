/-!
# Core Definitions: GF(2) Linear Algebra, XOR Circuits, and Word Weights

This module defines the foundational, zero-dependency, pure-kernel Lean 4.37.0
semantics for:
1. GF(2) inner products (`dotGF2`), matrix-vector multiplication (`matVecMul`),
   matrix multiplication (`matMul`), and matrix transposition (`transposeMat`)
   over `BitVec`.
2. General XOR straight-line programs (`GxorCircuit`) with exact Boolean gate
   evaluation (`evalGxor`), DAG validity (`validGxor`), and exact circuit depth
   (`gxorDepth`).
3. Strict in-place `s-XOR` (zero-ancilla / reversible CNOT) circuits
   (`SxorCircuit`) with exact register-machine evaluation (`evalSxor`),
   in-place validity (`validSxor`), and exact circuit depth (`sxorDepth`).
4. Word-level Hamming weight (`wordWeight`, specialized to `byteWeight` on
   `BitVec 32` and `nibbleWeight` on `BitVec 16`).
-/

namespace InvolutoryMDS

/-! ## 1. GF(2) Inner Product and Bit-Vector Operations -/

/-- Parity of the lowest `k` bits of a natural number `m`. -/
def parityBits : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, m => m.testBit k ^^ parityBits k m

/-- GF(2) dot product of two `n`-bit vectors. -/
def dotGF2 {n : Nat} (a b : BitVec n) : Bool :=
  parityBits n (a &&& b).toNat

/-- Helper building a bitmask from bits `0 .. k-1`. -/
def ofBitsAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => ofBitsAux f k ||| (if f k then 1 <<< k else 0)

/-- Construct a `BitVec n` from a bit predicate `Nat → Bool`. -/
def ofBits (n : Nat) (f : Nat → Bool) : BitVec n :=
  BitVec.ofNat n (ofBitsAux f n)

/-- Standard basis vector `e_i` in `BitVec n` (with bit `i` set, all others 0). -/
def basisVec (n i : Nat) : BitVec n :=
  BitVec.ofNat n (1 <<< i)

/-- The `n × n` identity matrix over GF(2) stored as a list of `n` row vectors. -/
def idMat (n : Nat) : List (BitVec n) :=
  List.ofFn (fun i : Fin n => basisVec n i.val)

/-- Matrix-vector product `M * x` over GF(2), where `M` has `m` rows of width `n`. -/
def matVecMul {n : Nat} (m : Nat) (M : List (BitVec n)) (x : BitVec n) : BitVec m :=
  ofBits m (fun i => dotGF2 (M.getD i 0#n) x)

/-- Helper accumulating `⨁_{j < k, a_j = 1} B[j]`. -/
def rowVecXorAux {k n : Nat} : Nat → BitVec k → List (BitVec n) → BitVec n → BitVec n
  | 0, _, _, acc => acc
  | j + 1, a, B, acc =>
    let acc' := if a.getLsbD j then acc ^^^ B.getD j 0#n else acc
    rowVecXorAux j a B acc'

/-- Multiply a single row vector `a : BitVec k` on the left of a matrix `B` (`k × n`). -/
def rowVecXor {k n : Nat} (a : BitVec k) (B : List (BitVec n)) : BitVec n :=
  rowVecXorAux k a B 0#n

/-- Matrix multiplication `A * B` over GF(2), where `A` is `m × k` and `B` is `k × n`. -/
def matMul {k n : Nat} (A : List (BitVec k)) (B : List (BitVec n)) : List (BitVec n) :=
  A.map (fun r => rowVecXor r B)

/-- Transpose an `m × n` matrix `M` over GF(2) into an `n × m` matrix. -/
def transposeMat {n : Nat} (m : Nat) (M : List (BitVec n)) : List (BitVec m) :=
  List.ofFn (fun j : Fin n => ofBits m (fun i => (M.getD i 0#n).getLsbD j.val))

/-! ## 2. General XOR Straight-Line Programs (`g-XOR`) -/

/-- A single 2-input XOR gate creating the next wire as `lhs ⊕ rhs`. -/
structure GxorGate where
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-- A `g-XOR` circuit on `n` input/output bits. -/
structure GxorCircuit (n : Nat) where
  gates : List GxorGate
  outs  : List Nat
  deriving DecidableEq, Repr

/-- Direct, shallow list lookup with default value (1 kernel frame per step). -/
def listAt {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => listAt xs k d

/-- Read wire `i` from a reverse-ordered wire list of length `len`. -/
def getRev {α : Type} (len : Nat) (rev : List α) (i : Nat) (d : α) : α :=
  if i < len then listAt rev (len - 1 - i) d else d

/-- Execute a list of `g-XOR` gates on a reverse-ordered wire list of length `len`. -/
def execGxorGates (len : Nat) (revWires : List Bool) : List GxorGate → List Bool
  | [] => revWires
  | g :: gs =>
    let v := getRev len revWires g.lhs false ^^ getRev len revWires g.rhs false
    execGxorGates (len + 1) (v :: revWires) gs

/-- Evaluate a `g-XOR` circuit directly on an `n`-bit input vector. -/
def evalGxor {n : Nat} (c : GxorCircuit n) (x : BitVec n) : BitVec n :=
  let initRev := (List.ofFn (fun i : Fin n => x.getLsbD i.val)).reverse
  let finalRev := execGxorGates n initRev c.gates
  let totalLen := n + c.gates.length
  ofBits n (fun i => getRev totalLen finalRev (c.outs.getD i 0) false)

/-- Check that every gate in a `g-XOR` circuit respects topological DAG order with distinct inputs. -/
def validGxorGatesAux : Nat → List GxorGate → Bool
  | _, [] => true
  | nextWire, g :: gs =>
    (g.lhs < nextWire) && (g.rhs < nextWire) && (g.lhs != g.rhs) &&
      validGxorGatesAux (nextWire + 1) gs

/-- Full structural validity check for a `g-XOR` circuit. -/
def validGxor {n : Nat} (c : GxorCircuit n) : Bool :=
  let totalWires := n + c.gates.length
  (c.outs.length == n) &&
    validGxorGatesAux n c.gates &&
    c.outs.all (fun o => o < totalWires)

/-- Compute wire depths for a `g-XOR` gate sequence in reverse-list order
    (top-level `if` ensures strict eager reduction in the Lean kernel). -/
def execGxorDepths (len : Nat) (revDepths : List Nat) : List GxorGate → List Nat
  | [] => revDepths
  | g :: gs =>
    let a := getRev len revDepths g.lhs 0
    let b := getRev len revDepths g.rhs 0
    if Nat.blt a b then execGxorDepths (len + 1) ((b + 1) :: revDepths) gs
    else execGxorDepths (len + 1) ((a + 1) :: revDepths) gs

/-- Strict tail-recursive maximum depth over a list of output wires. -/
def foldMaxDepth (totalLen : Nat) (finalRev : List Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | o :: os =>
    let v := getRev totalLen finalRev o 0
    if Nat.blt acc v then foldMaxDepth totalLen finalRev v os
    else foldMaxDepth totalLen finalRev acc os

/-- Exact circuit depth of a `g-XOR` circuit (maximum depth across all `n` output wires). -/
def gxorDepth {n : Nat} (c : GxorCircuit n) : Nat :=
  let finalRev := execGxorDepths n (List.replicate n 0) c.gates
  let totalLen := n + c.gates.length
  foldMaxDepth totalLen finalRev 0 c.outs

/-- Execute a `g-XOR` gate sequence symbolically on reverse-ordered `n`-bit row masks. -/
def execGxorMasks {n : Nat} (len : Nat) (revMasks : List (BitVec n)) :
    List GxorGate → List (BitVec n)
  | [] => revMasks
  | g :: gs =>
    let m := getRev len revMasks g.lhs 0#n ^^^ getRev len revMasks g.rhs 0#n
    execGxorMasks (len + 1) (m :: revMasks) gs

/-- Exact `n × n` binary matrix computed by a `g-XOR` circuit. -/
def gxorMatrix {n : Nat} (c : GxorCircuit n) : List (BitVec n) :=
  let finalRev := execGxorMasks n (idMat n).reverse c.gates
  let totalLen := n + c.gates.length
  List.ofFn (fun i : Fin n => getRev totalLen finalRev (c.outs.getD i.val 0) 0#n)

/-! ## 3. Strict In-Place `s-XOR` (Zero-Ancilla CNOT) Circuits -/

/-- A strict in-place `s-XOR` gate executing `reg[dst] := reg[dst] ⊕ reg[src]`. -/
structure SxorGate where
  dst : Nat
  src : Nat
  deriving DecidableEq, Repr

/-- A strict in-place `s-XOR` circuit on `n` registers with final wire relabeling `perm`. -/
structure SxorCircuit (n : Nat) where
  gates : List SxorGate
  perm  : List Nat
  deriving DecidableEq, Repr

/-- Execute a list of in-place `s-XOR` gates on an `n`-bit register file. -/
def execSxorGates (regs : List Bool) : List SxorGate → List Bool
  | [] => regs
  | g :: gs =>
    execSxorGates (regs.set g.dst (regs.getD g.dst false ^^ regs.getD g.src false)) gs

/-- Evaluate a strict in-place `s-XOR` circuit directly on an `n`-bit input vector. -/
def evalSxor {n : Nat} (c : SxorCircuit n) (x : BitVec n) : BitVec n :=
  let initRegs := List.ofFn (fun i : Fin n => x.getLsbD i.val)
  let finalRegs := execSxorGates initRegs c.gates
  ofBits n (fun i => finalRegs.getD (c.perm.getD i 0) false)

/-- Strict in-place validity: every gate writes to one of the `n` registers (`dst ≠ src`)
    with zero auxiliary wires, and `perm` is a bijection on `{0, ..., n - 1}`. -/
def validSxor {n : Nat} (c : SxorCircuit n) : Bool :=
  c.gates.all (fun g => g.dst < n && g.src < n && g.dst != g.src) &&
    (c.perm.length == n) &&
    (List.range n).all (fun k => c.perm.contains k)

/-- Compute register depths for an in-place `s-XOR` gate sequence. -/
def execSxorDepths (depths : List Nat) : List SxorGate → List Nat
  | [] => depths
  | g :: gs =>
    let d := max (depths.getD g.dst 0) (depths.getD g.src 0) + 1
    execSxorDepths (depths.set g.dst d) gs

/-- Exact circuit depth of an in-place `s-XOR` circuit. -/
def sxorDepth {n : Nat} (c : SxorCircuit n) : Nat :=
  let finalDepths := execSxorDepths (List.replicate n 0) c.gates
  finalDepths.foldl max 0

/-- Execute an in-place `s-XOR` gate sequence symbolically on `n`-bit row masks. -/
def execSxorMasks {n : Nat} (masks : List (BitVec n)) : List SxorGate → List (BitVec n)
  | [] => masks
  | g :: gs =>
    execSxorMasks (masks.set g.dst (masks.getD g.dst 0#n ^^^ masks.getD g.src 0#n)) gs

/-- Exact `n × n` binary matrix computed by a strict in-place `s-XOR` circuit. -/
def sxorMatrix {n : Nat} (c : SxorCircuit n) : List (BitVec n) :=
  let finalMasks := execSxorMasks (idMat n) c.gates
  List.ofFn (fun i : Fin n => finalMasks.getD (c.perm.getD i.val 0) 0#n)

/-! ## 4. Word-Level Blocks and Hamming Weight -/

/-- Extract the `b`-th `w`-bit word (`b ∈ {0, 1, 2, 3}`) from a `(4 * w)`-bit vector. -/
def blockOf {w : Nat} (x : BitVec (4 * w)) (b : Fin 4) : BitVec w :=
  ofBits w (fun i => x.getLsbD (b.val * w + i))

/-- Number of nonzero `w`-bit words in a `(4 * w)`-bit vector (`0..4`). -/
def wordWeight {w : Nat} (x : BitVec (4 * w)) : Nat :=
  (if blockOf x 0 != 0#w then 1 else 0) +
  (if blockOf x 1 != 0#w then 1 else 0) +
  (if blockOf x 2 != 0#w then 1 else 0) +
  (if blockOf x 3 != 0#w then 1 else 0)

/-- Number of nonzero bytes (8-bit words) in a 32-bit state vector. -/
abbrev byteWeight (x : BitVec 32) : Nat := wordWeight (w := 8) x

/-- Number of nonzero nibbles (4-bit words) in a 16-bit state vector. -/
abbrev nibbleWeight (x : BitVec 16) : Nat := wordWeight (w := 4) x

end InvolutoryMDS
