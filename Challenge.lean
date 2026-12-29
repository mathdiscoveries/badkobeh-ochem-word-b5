/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Palomar Challenge: Badkobeh–Ochem's 5-Letter Word `b₅`

Self-contained Lean 4 + Mathlib statements resolving all four questions and
observations (Q1, Q2, O1, O2) from Badkobeh and Ochem (*Theoret. Comput. Sci.*
588, 2015) and all ten theorem parts (Theorems 1–5) of the companion paper for
the fixed point `b₅ = f₅^ω(0)` of `0 ↦ 01, 1 ↦ 23, 2 ↦ 4, 3 ↦ 21, 4 ↦ 0`:
5-interval exchange coding and orbit map, bipartite XYX sign law and odd-cycle
avoidance, factor complexity hierarchy (`4n + 1`, `2n + 1`, `n + 1`) and
`σ₀₁ ∘ π₃` factorization, exact Rote–Fibonacci pointwise/transducer identity
and `2n` complexity for `n ≥ 1`, sharp second-order critical-exponent bounds, square-freeness,
Fibonacci closed form of the extremal branch, asymptotic critical exponent,
irrationality, geometric reversal-swap symmetry, `F₅` avoidance, unbounded
balance defect, and the 5th-order and single-seed `A005252` length recurrences.
-/

@[expose] public section

namespace BadkobehOchemB5Challenge

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- Prefix of length `n` of an infinite word `W : ℕ → α`. -/
def prefixOf {α : Type*} (W : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => W i.val

/-- `u` occurs as a contiguous factor of the infinite word `W : ℕ → α`. -/
def IsFactorInf {α : Type*} (u : List α) (W : ℕ → α) : Prop :=
  ∃ i : ℕ, ∀ j (hj : j < u.length), W (i + j) = u[j]

/-- Apply a morphism `f : α → List β` to a finite word `w : List α`. -/
def applyMorph {α β : Type*} (f : α → List β) (w : List α) : List β :=
  w.flatMap f

/-- Iterate an endomorphism `f : α → List α` `n` times on `w`. -/
def iterMorph {α : Type*} (f : α → List α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => applyMorph f (iterMorph f n w)

/-- Badkobeh and Ochem's 5-letter morphism `f₅ : {0,1,2,3,4} → {0,1,2,3,4}^*`:
`0 ↦ 01`, `1 ↦ 23`, `2 ↦ 4`, `3 ↦ 21`, `4 ↦ 0`. -/
def fB5 : Fin 5 → List (Fin 5)
  | 0 => [0, 1]
  | 1 => [2, 3]
  | 2 => [4]
  | 3 => [2, 1]
  | 4 => [0]

/-- The infinite fixed point `b₅ = f₅^ω(0)`. Since `|f₅^i(0)| > i` for every `i`,
`.getD i 0` extracts the exact `i`-th letter. -/
def b5 (i : ℕ) : Fin 5 :=
  (iterMorph fB5 i [0]).getD i 0

/-- Left eigenvector weights for `-1 / φ` giving the 3-interval exchange translations. -/
noncomputable def l' : Fin 5 → ℝ
  | 0 => 1
  | 1 => -φ
  | 2 => 1 + φ
  | 3 => -φ
  | 4 => -φ

/-- Cumulative orbit coordinate `λ'(w) = ∑_{a ∈ w} l'(a)` along a finite prefix `w`. -/
noncomputable def lambda' (w : List (Fin 5)) : ℝ :=
  (w.map l').sum

/-- Set of length-`n` factors of an infinite word `W : ℕ → α`. -/
def FactorsOfLen {α : Type*} (W : ℕ → α) (n : ℕ) : Set (List α) :=
  { w : List α | w.length = n ∧ IsFactorInf w W }

/-- `Set.ncard` of the length-`n` factor set, giving the factor count when finite and 0 otherwise. -/
noncomputable def factorComplexity {α : Type*} (W : ℕ → α) (n : ℕ) : ℕ :=
  (FactorsOfLen W n).ncard

/-- Fibonacci morphism `0 ↦ 01, 1 ↦ 0` on `Bool` (`false = 0`, `true = 1`). -/
def fibMorph : Bool → List Bool
  | false => [false, true]
  | true => [false]

/-- The infinite Fibonacci word `f = fibMorph^ω(0)`. -/
def fibWord (i : ℕ) : Bool :=
  (iterMorph fibMorph i [false]).getD i false

/-- Badkobeh and Ochem's binary projection `g_fib : 0 ↦ 01, 1 ↦ 0, 2 ↦ 1, 3 ↦ 0, 4 ↦ 0`. -/
def gFib : Fin 5 → List Bool
  | 0 => [false, true]
  | 1 => [false]
  | 2 => [true]
  | 3 => [false]
  | 4 => [false]

/-- The infinite binary image `g_fib(b₅)`. -/
def gFibB5 (i : ℕ) : Bool :=
  (applyMorph gFib (prefixOf b5 (i + 1))).getD i false

/-- Badkobeh and Ochem's erasing binary projection
`g_rf : 0 ↦ 01, 1 ↦ 10, 2 ↦ ε, 3 ↦ 11, 4 ↦ 00`. -/
def gRf : Fin 5 → List Bool
  | ⟨0, _⟩ => [false, true]
  | ⟨1, _⟩ => [true, false]
  | ⟨2, _⟩ => []
  | ⟨3, _⟩ => [true, true]
  | ⟨4, _⟩ => [false, false]

/-- The infinite binary image `g_rf(b₅)`. Every prefix of length `2(k + 1)` of `b₅`
maps under `g_rf` to a binary word of length strictly exceeding `k`. -/
def gRfB5 (k : ℕ) : Bool :=
  (applyMorph gRf (prefixOf b5 (2 * (k + 1)))).getD k false

/-- The Rote–Fibonacci word `r`: `r(0) = 0`, `r(k + 1) = r(k) ⊕ ¬f(k + 1)`. -/
def roteFib : ℕ → Bool
  | 0 => false
  | k + 1 => xor (roteFib k) (!(fibWord (k + 1)))

/-- `p` is a period of the finite word `w`. -/
def IsPeriod {α : Type*} (w : List α) (p : ℕ) : Prop :=
  ∀ i : ℕ, ∀ hi : i + p < w.length, w[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i p) hi) = w[i + p]'hi

/-- Set of fractional repetition exponents `|w| / p` over factors `w` of `W` and periods `p ≥ 1`. -/
def ExponentSet {α : Type*} (W : ℕ → α) : Set ℝ :=
  { e : ℝ | ∃ w p, IsFactorInf w W ∧ 1 ≤ p ∧ IsPeriod w p ∧ e = (w.length : ℝ) / (p : ℝ) }

/-- Real `sSup` of the repetition exponents, giving their supremum when bounded above and 0 otherwise. -/
noncomputable def critExp {α : Type*} (W : ℕ → α) : ℝ :=
  sSup (ExponentSet W)

/-- Set of repetition deficits `φ p - 2(|w| - p)` over factors `w` of `W` and periods `p ≥ 1`. -/
def DeficitSet (W : ℕ → Fin 5) : Set ℝ :=
  { d : ℝ | ∃ w : List (Fin 5), ∃ p : ℕ,
      IsFactorInf w W ∧ 1 ≤ p ∧ IsPeriod w p ∧
      d = φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ)) }

/-- Set of repetition exponents with period `p ≥ max 1 L`. -/
def AsympExponentSet (W : ℕ → Fin 5) (L : ℕ) : Set ℝ :=
  { r : ℝ | ∃ w : List (Fin 5), ∃ p : ℕ,
      IsFactorInf w W ∧ L ≤ p ∧ 1 ≤ p ∧ IsPeriod w p ∧ r = (w.length : ℝ) / (p : ℝ) }

/-- Letter involution swapping `3 ↔ 4` and fixing `0, 1, 2`. -/
def swap34 : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3

/-- Word reversal composed with the `3 ↔ 4` involution. -/
def revSwap34 (w : List (Fin 5)) : List (Fin 5) :=
  w.reverse.map swap34

/-- Ternary 3-IET coding collapse `π₃ : 0 ↦ 1, 1 ↦ 0, 2 ↦ 2, 3 ↦ 0, 4 ↦ 0`. -/
def pi3 : Fin 5 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0

/-- The ternary 3-interval exchange image `π₃(b₅)`. -/
def pi3B5 (p : ℕ) : Fin 3 :=
  pi3 (b5 p)

/-- Symmetric 3-interval exchange transformation `T` on `J \ {-1/2, (φ - 1)/2}` translating
`P₂` by `+φ²`, `P₀` by `+1`, and `P₄ ∪ P₁ ∪ P₃` by `-φ`. -/
noncomputable def ietT (x : ℝ) : ℝ :=
  @ite ℝ (x < -1 / 2) (Classical.propDecidable _) (x + φ ^ 2)
    (@ite ℝ (x < (φ - 1) / 2) (Classical.propDecidable _) (x + 1) (x - φ))

/-- Lower endpoint of the open letter interval `P_a` in `ℝ`. -/
noncomputable def intervalLo : Fin 5 → ℝ
  | 0 => -1 / 2
  | 1 => φ / 2
  | 2 => -φ ^ 2 / 2
  | 3 => φ
  | 4 => (φ - 1) / 2

/-- Upper endpoint of the open letter interval `P_a` in `ℝ`. -/
noncomputable def intervalHi : Fin 5 → ℝ
  | 0 => (φ - 1) / 2
  | 1 => φ
  | 2 => -1 / 2
  | 3 => φ ^ 3 / 2
  | 4 => φ / 2

/-- Membership predicate `x ∈ P_a` for the five open coding intervals. -/
def InLetterInterval (a : Fin 5) (x : ℝ) : Prop :=
  intervalLo a < x ∧ x < intervalHi a

/-- Affine involution `S(x) = φ / 2 - x` on `J = (-φ²/2, φ³/2)`. -/
noncomputable def invS (x : ℝ) : ℝ :=
  φ / 2 - x

/-- A loopless directed graph on vertex type `V`, where each arc `u → v` represents
the XYX-formula fragment `X_u X_v X_u`. -/
structure LooplessDigraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

/-- Occurrence of the XYX-formula of `G` in an infinite word `W : ℕ → α`. -/
def OccursDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ∃ h : V → List α, (∀ v, h v ≠ []) ∧ ∀ u v, G.adj u v → IsFactorInf (h u ++ h v ++ h u) W

/-- Avoidance of the XYX-formula of `G` in an infinite word `W : ℕ → α`. -/
def AvoidsDigraphInf {V α : Type*} (G : LooplessDigraph V) (W : ℕ → α) : Prop :=
  ¬ OccursDigraphInf G W

/-- Symmetric underlying undirected adjacency of a digraph `G`. -/
def UndirAdj {V : Type*} (G : LooplessDigraph V) (u v : V) : Prop :=
  G.adj u v ∨ G.adj v u

/-- The underlying undirected graph of `G` contains an odd closed walk of length `2k + 1`. -/
def HasOddCycle {V : Type*} (G : LooplessDigraph V) : Prop :=
  ∃ k : ℕ, ∃ cyc : Fin (2 * k + 1) → V,
    ∀ i : Fin (2 * k + 1),
      UndirAdj G (cyc i) (cyc ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos (2 * k))⟩)

/-- Symmetric XYX relation graph `Rel(b₅)` on nonempty finite words over `Fin 5`. -/
def RelB5 (u v : List (Fin 5)) : Prop :=
  u ≠ [] ∧ v ≠ [] ∧ (IsFactorInf (u ++ v ++ u) b5 ∨ IsFactorInf (v ++ u ++ v) b5)

/-- The cyclic 3-tournament `C₃` on `Fin 3` (`0 → 1 → 2 → 0`). -/
def C3 : LooplessDigraph (Fin 3) where
  adj i j := (i.val + 1) % 3 = j.val
  loopless v :=
    match v.val, v.isLt with
    | 0, _ => fun h => Nat.noConfusion h
    | 1, _ => fun h => Nat.noConfusion (Nat.succ.inj h)
    | 2, _ => fun h => Nat.noConfusion h
    | _ + 3, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 _))

/-- The transitive tournament `TT_k` on `Fin k` (`i → j ↔ i < j`). -/
def TT (k : ℕ) : LooplessDigraph (Fin k) where
  adj i j := i.val < j.val
  loopless v := Nat.lt_irrefl v.val

/-- The complete loopless digraph `K_n` on `Fin n` (`i → j ↔ i ≠ j`). -/
def Kn (n : ℕ) : LooplessDigraph (Fin n) where
  adj i j := i ≠ j
  loopless _ h := h rfl

/-- The 3-IET-to-Sturmian morphism `σ₀₁ : 0 ↦ 0, 1 ↦ 01, 2 ↦ 1`. -/
def sigma01 : Fin 3 → List Bool
  | ⟨0, _⟩ => [false]
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true]

/-- The infinite binary image `σ₀₁(π₃(b₅))`. -/
def sigma01Pi3B5 (k : ℕ) : Bool :=
  (applyMorph sigma01 (prefixOf pi3B5 (k + 1))).getD k false

/-- Single step of the 2-state Rote–Fibonacci transducer `T₀` from state `false` (`0 ↦ 00`, `1 ↦ 0`)
and state `true` (`0 ↦ 11`, `1 ↦ 1`), flipping state after each input symbol. -/
def roteTransStep (st : Bool) (c : Bool) : List Bool × Bool :=
  match st, c with
  | false, false => ([false, false], true)
  | false, true  => ([false], true)
  | true,  false => ([true, true], false)
  | true,  true  => ([true], false)

/-- Finite-word evaluation of the 2-state transducer starting from state `st`. -/
def roteTransAux : Bool → List Bool → List Bool
  | _, [] => []
  | st, c :: rest =>
    let p := roteTransStep st c
    p.1 ++ roteTransAux p.2 rest

/-- Infinite output `T₀(f)` of the 2-state transducer on the Fibonacci word `f`. -/
def roteFibTransducer (k : ℕ) : Bool :=
  (roteTransAux false (prefixOf fibWord (k + 1))).getD k false

/-- Standard Fibonacci numbers `F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n`. -/
def fibNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

/-- Set of repetition exponents restricted to factor length `|w| ≥ L`. -/
def AsympExponentLenSet (W : ℕ → Fin 5) (L : ℕ) : Set ℝ :=
  { r : ℝ | ∃ w : List (Fin 5), ∃ p : ℕ,
      IsFactorInf w W ∧ L ≤ w.length ∧ 1 ≤ p ∧ IsPeriod w p ∧ r = (w.length : ℝ) / (p : ℝ) }

/-- Badkobeh and Ochem's 16-element forbidden factor set `F₅` (Theorem 1 of Badkobeh–Ochem 2015). -/
def badkobehOchemF5 : List (List (Fin 5)) :=
  [[0, 2], [0, 3], [1, 3], [1, 4], [2, 0], [2, 4], [3, 1], [3, 2],
   [4, 0], [4, 1], [4, 3], [1, 2, 1], [2, 1, 2], [3, 0, 4],
   [3, 4, 2, 3], [4, 2, 3, 4]]

/-- OEIS `A005252` (offset 0): `1, 1, 1, 1, 2, 4, 7, 11, 17, 27, 44, ...`. -/
def a005252 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 => 2 * a005252 (n + 3) + a005252 n - a005252 (n + 2)

/-- **5-Interval Exchange Coding**: For every `p : ℕ`, the cumulative weight
`x_p = λ'(b₅[0..p))` lies strictly in `(-φ²/2, φ³/2)` and `b₅(p)` is uniquely
determined by which of the five open subintervals `P₂, P₀, P₄, P₁, P₃` contains `x_p`. -/
theorem b5_codes_interval_translation (p : ℕ) :
    let x_p := lambda' (prefixOf b5 p)
    (-φ ^ 2 / 2 < x_p ∧ x_p < φ ^ 3 / 2) ∧
    (b5 p = 2 ↔ -φ ^ 2 / 2 < x_p ∧ x_p < -1 / 2) ∧
    (b5 p = 0 ↔ -1 / 2 < x_p ∧ x_p < (φ - 1) / 2) ∧
    (b5 p = 4 ↔ (φ - 1) / 2 < x_p ∧ x_p < φ / 2) ∧
    (b5 p = 1 ↔ φ / 2 < x_p ∧ x_p < φ) ∧
    (b5 p = 3 ↔ φ < x_p ∧ x_p < φ ^ 3 / 2) := by
  sorry

/-- **Question (Q1)**: For every `n : ℕ`, `b₅` has exact factor complexity `4n + 1`. -/
theorem b5_factor_complexity (n : ℕ) :
    factorComplexity b5 n = 4 * n + 1 := by
  sorry

/-- **Observation (O1)**: `g_fib(b₅)` has the exact same length-`n` factors as
the Fibonacci word `f` for every `n : ℕ`, with complexity `n + 1`. -/
theorem b5_sturmian_projection (n : ℕ) :
    FactorsOfLen gFibB5 n = FactorsOfLen fibWord n ∧
    factorComplexity gFibB5 n = n + 1 := by
  sorry

/-- **Observation (O2)**: `g_rf(b₅)` has the exact same length-`n` factors as
the Rote–Fibonacci word `r` for every `n : ℕ`, with complexity `2n` for `n ≥ 1`. -/
theorem b5_rote_fibonacci_projection (n : ℕ) :
    FactorsOfLen gRfB5 n = FactorsOfLen roteFib n ∧
    (1 ≤ n → factorComplexity gRfB5 n = 2 * n) := by
  sorry

/-- **Question (Q2)**: The critical exponent of `b₅` is exactly `(5 + √5) / 4`
and is strictly unattained by any factor. -/
theorem b5_critical_exponent :
    critExp b5 = (5 + Real.sqrt 5) / 4 ∧
    ¬ ∃ w p, IsFactorInf w b5 ∧ 1 ≤ p ∧ IsPeriod w p ∧
      (w.length : ℝ) / (p : ℝ) = (5 + Real.sqrt 5) / 4 := by
  sorry

/-- **Sharp Second-Order Critical-Exponent Bound and Deficit Infimum**:
Every factor `w` of `b₅` with period `p ≥ 1` satisfies
`|w|/p < (5 + √5)/4 - (7 - √5)/(8p)`, and the infimum of `φp - 2(|w| - p)` is
exactly `(7 - √5)/4` and is never attained. -/
theorem b5_sharp_second_order_and_deficit :
    sInf (DeficitSet b5) = (7 - Real.sqrt 5) / 4 ∧
    (∀ w p, IsFactorInf w b5 → 1 ≤ p → IsPeriod w p →
      (w.length : ℝ) / (p : ℝ) < (5 + Real.sqrt 5) / 4 - (7 - Real.sqrt 5) / (8 * (p : ℝ))) ∧
    ¬ ∃ w p, IsFactorInf w b5 ∧ 1 ≤ p ∧ IsPeriod w p ∧
      φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ)) = (7 - Real.sqrt 5) / 4 := by
  sorry

/-- **Asymptotic Critical Exponent and Irrationality**:
`E*(b₅) = (5 + √5) / 4` (for every period threshold `L`) and `E(b₅)` is irrational. -/
theorem b5_asymp_critExp_and_irrational :
    (∀ L : ℕ, sSup (AsympExponentSet b5 L) = (5 + Real.sqrt 5) / 4) ∧
    Irrational (critExp b5) := by
  sorry

/-- **Reversal–Swap Symmetry**: The factor language of `b₅` is invariant under
reversal composed with swapping `3 ↔ 4`. -/
theorem b5_language_rev_swap34_invariant (w : List (Fin 5)) :
    IsFactorInf w b5 ↔ IsFactorInf (revSwap34 w) b5 := by
  sorry

/-- **Ternary 3-IET Complexity**: The 3-letter collapse `π₃(b₅)` has exact
factor complexity `2n + 1` for every `n : ℕ`. -/
theorem pi3B5_factor_complexity (n : ℕ) :
    factorComplexity pi3B5 n = 2 * n + 1 := by
  sorry

/-- **Unbounded Balance Defect**: `b₅` is not `C`-balanced for any `C : ℕ`. -/
theorem b5_not_C_balanced (C : ℕ) :
    ∃ n : ℕ, ∃ u v : List (Fin 5), ∃ a : Fin 5,
      u.length = n ∧ v.length = n ∧ IsFactorInf u b5 ∧ IsFactorInf v b5 ∧
      (C : ℤ) < |(u.count a : ℤ) - (v.count a : ℤ)| := by
  sorry

/-- **5th-Order `A005252` Length Recurrence**:
`|f₅^{k+5}(w)| + |f₅^{k+2}(w)| = |f₅^{k+4}(w)| + |f₅^{k+3}(w)| + |f₅^{k+1}(w)| + |f₅^k(w)|`
for every finite word `w` and `k : ℕ`. -/
theorem fB5_iter_length_rec (w : List (Fin 5)) (k : ℕ) :
    (iterMorph fB5 (k + 5) w).length + (iterMorph fB5 (k + 2) w).length =
    (iterMorph fB5 (k + 4) w).length + (iterMorph fB5 (k + 3) w).length +
    (iterMorph fB5 (k + 1) w).length + (iterMorph fB5 k w).length := by
  sorry

/-- **Theorem 1(A) Orbit Equation**: The 3-interval exchange `T` maps `J \ {-1/2, (φ - 1)/2}`
into `J = (-φ²/2, φ³/2)`, and the prefix orbit satisfies `x_{p+1} = T(x_p)` for every `p : ℕ`. -/
theorem b5_orbit_iet_eq :
    (∀ x : ℝ, -φ ^ 2 / 2 < x → x < φ ^ 3 / 2 → x ≠ -1 / 2 → x ≠ (φ - 1) / 2 →
      -φ ^ 2 / 2 < ietT x ∧ ietT x < φ ^ 3 / 2) ∧
    (∀ p : ℕ,
      let x_p := lambda' (prefixOf b5 p)
      x_p ≠ -1 / 2 ∧ x_p ≠ (φ - 1) / 2 ∧
      lambda' (prefixOf b5 (p + 1)) = ietT x_p) := by
  sorry

/-- **Theorem 1(B) Opposite-Sign Law and Bipartite XYX Relation Graph**:
Whenever `u ++ v ++ u` (`u, v` nonempty) occurs in `b₅`, `λ'(u) ≠ 0`, `λ'(v) ≠ 0`,
`λ'(u) * λ'(v) < 0`, and `|λ'(u ++ v)| < |λ'(u)|`. Hence `Rel(b₅)` is properly
2-colored by the sign indicator `u ↦ 1_{λ'(u) > 0}`. -/
theorem b5_uvu_opposite_signs_and_bipartite :
    (∀ u v : List (Fin 5), u ≠ [] → v ≠ [] → IsFactorInf (u ++ v ++ u) b5 →
      lambda' u ≠ 0 ∧ lambda' v ≠ 0 ∧
      lambda' u * lambda' v < 0 ∧
      |lambda' (u ++ v)| < |lambda' u|) ∧
    (∃ col : List (Fin 5) → Bool,
      (∀ u : List (Fin 5), col u = true ↔ 0 < lambda' u) ∧
      (∀ u v : List (Fin 5), RelB5 u v → col u ≠ col v)) := by
  sorry

/-- **Theorem 1(B) Odd-Cycle XYX Avoidance**:
`b₅` avoids the XYX-formula of every loopless digraph whose underlying undirected
graph contains an odd cycle. -/
theorem b5_avoids_odd_cycle_xyx {V : Type*} (G : LooplessDigraph V)
    (hodd : HasOddCycle G) : AvoidsDigraphInf G b5 := by
  sorry

/-- **Theorem 1(B) Explicit Odd-Cycle Avoidance**:
`b₅` avoids the XYX-formulas of `C₃`, every transitive tournament `TT_n` (`n ≥ 3`),
and every complete loopless digraph `K_n` (`n ≥ 3`). -/
theorem b5_avoids_C3_TT_Kn :
    AvoidsDigraphInf C3 b5 ∧
    (∀ n : ℕ, 3 ≤ n → AvoidsDigraphInf (TT n) b5) ∧
    (∀ n : ℕ, 3 ≤ n → AvoidsDigraphInf (Kn n) b5) := by
  sorry

/-- **Theorem 2(B) Factorization and Fibonacci Complexity**:
`g_fib = σ₀₁ ∘ π₃` on finite words and on `b₅`, and `p_f(n) = n + 1` for every `n : ℕ`. -/
theorem b5_gFib_factorization_and_fib_complexity :
    (∀ w : List (Fin 5), applyMorph gFib w = applyMorph sigma01 (w.map pi3)) ∧
    (∀ k : ℕ, gFibB5 k = sigma01Pi3B5 k) ∧
    (∀ n : ℕ, factorComplexity fibWord n = n + 1) := by
  sorry

/-- **Theorem 3(A) Pointwise Rote–Fibonacci Identity and Transducer Equivalence**:
The 2-state transducer output `T₀(f)` equals `r` letter-for-letter, `g_rf(b₅)[0] = 0`,
`g_rf(b₅)[k + 1] = ¬r[k]`, and the complemented first differences of `g_rf(b₅)` equal `f`. -/
theorem b5_rote_fibonacci_pointwise_and_transducer :
    (∀ k : ℕ, roteFibTransducer k = roteFib k) ∧
    gRfB5 0 = false ∧
    (∀ k : ℕ, gRfB5 (k + 1) = !(roteFib k)) ∧
    (∀ k : ℕ, (gRfB5 k == gRfB5 (k + 1)) = fibWord k) ∧
    (∀ k : ℕ, (roteFib k == roteFib (k + 1)) = fibWord (k + 1)) := by
  sorry

/-- **Theorem 3(B) Complement Invariance and Rote Complexity**:
Both `g_rf(b₅)` and `r` have factor languages closed under bitwise complement,
`p_r(n) = 2n` for all `n ≥ 1`, and `p_{g_rf(b₅)}(0) = 1`. -/
theorem b5_rote_fibonacci_compl_invariant_and_complexity :
    (∀ w : List Bool, IsFactorInf w gRfB5 ↔ IsFactorInf (w.map Bool.not) gRfB5) ∧
    (∀ w : List Bool, IsFactorInf w roteFib ↔ IsFactorInf (w.map Bool.not) roteFib) ∧
    (∀ n : ℕ, 1 ≤ n → factorComplexity roteFib n = 2 * n) ∧
    factorComplexity gRfB5 0 = 1 := by
  sorry

/-- **Theorem 4(A) Strict Deficit Lower Bound and Square-Freeness**:
Every factor `w` of `b₅` with period `p ≥ 1` satisfies
`φ p - 2(|w| - p) > (7 - √5)/4 = 2 - φ/2`, and `b₅` is square-free. -/
theorem b5_sharp_deficit_gt_and_squarefree :
    (7 - Real.sqrt 5) / 4 = 2 - φ / 2 ∧
    (∀ w : List (Fin 5), ∀ p : ℕ, IsFactorInf w b5 → 1 ≤ p → IsPeriod w p →
      (7 - Real.sqrt 5) / 4 < φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ))) ∧
    (∀ u : List (Fin 5), u ≠ [] → ¬ IsFactorInf (u ++ u) b5) := by
  sorry

/-- **Theorem 4(B) Extremal Fibonacci Closed Form, Optimality, and Length-Threshold `E*`**:
For every `j : ℕ`, there is a periodic factor `w` of `b₅` with period `p ≥ φ^(6 + 6j)` whose
shifted deficit equals `E_j = -F_{12 + 6j} + F_{11 + 6j} φ = φ^{-(11 + 6j)} > 0`;
the sharp bound is approached with arbitrarily large periods `p ≥ P₀`; and
the length-threshold asymptotic critical exponent equals `(5 + √5)/4 = 1 + φ/2`. -/
theorem b5_extremal_fib_closed_form_and_optimal :
    (∀ j : ℕ,
      ∃ w : List (Fin 5), ∃ p : ℕ,
        w ≠ [] ∧ IsFactorInf w b5 ∧ 1 ≤ p ∧ φ ^ (6 + 6 * j) ≤ (p : ℝ) ∧ IsPeriod w p ∧
        2 * (φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ))) - (4 - φ) =
          -(fibNat (12 + 6 * j) : ℝ) + (fibNat (11 + 6 * j) : ℝ) * φ ∧
        -(fibNat (12 + 6 * j) : ℝ) + (fibNat (11 + 6 * j) : ℝ) * φ =
          1 / φ ^ (11 + 6 * j) ∧
        0 < 1 / φ ^ (11 + 6 * j)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ P₀ : ℕ,
      ∃ w : List (Fin 5), ∃ p : ℕ,
        w ≠ [] ∧ IsFactorInf w b5 ∧ 1 ≤ p ∧ P₀ ≤ p ∧ IsPeriod w p ∧
        φ * (p : ℝ) - 2 * ((w.length : ℝ) - (p : ℝ)) < (7 - Real.sqrt 5) / 4 + ε ∧
        (5 + Real.sqrt 5) / 4 - (7 - Real.sqrt 5 + ε) / (8 * (p : ℝ)) < (w.length : ℝ) / (p : ℝ)) ∧
    (∀ L : ℕ, sSup (AsympExponentLenSet b5 L) = (5 + Real.sqrt 5) / 4) ∧
    (5 + Real.sqrt 5) / 4 = 1 + φ / 2 := by
  sorry

/-- **Theorem 5(A) Geometric Involution Symmetry**:
The affine involution `S(x) = φ/2 - x` satisfies `S(T(P_a)) = P_{swap34 a}` and
`T(S(T(x))) = S(x)` for every letter `a : Fin 5` and every `x ∈ P_a`. -/
theorem b5_invS_symmetry :
    (∀ a : Fin 5, ∀ x : ℝ, InLetterInterval a x →
      InLetterInterval (swap34 a) (invS (ietT x)) ∧ ietT (invS (ietT x)) = invS x) ∧
    (∀ a : Fin 5, ∀ y : ℝ,
      InLetterInterval (swap34 a) y ↔ ∃ x : ℝ, InLetterInterval a x ∧ invS (ietT x) = y) := by
  sorry

/-- **Theorem 5(A) `F₅` Invariance and Avoidance**:
Badkobeh and Ochem's 16-element set `F₅` is invariant under `revSwap34`, and `b₅`
avoids every factor in `F₅`. -/
theorem b5_avoids_F5_and_invariant :
    (∀ w ∈ badkobehOchemF5, revSwap34 w ∈ badkobehOchemF5) ∧
    (∀ w ∈ badkobehOchemF5, ¬ IsFactorInf w b5) := by
  sorry

/-- **Theorem 5(A) Single-Seed `A005252` Length Sequence**:
`a005252` satisfies the exact 4th-order recurrence `a(n+4) + a(n+2) = 2 a(n+3) + a(n)`,
and for every `k : ℕ`, `|f₅^k([0])| = a005252 (k + 3)`. -/
theorem fB5_iter_zero_length_eq_a005252 :
    (∀ n : ℕ, a005252 (n + 4) + a005252 (n + 2) = 2 * a005252 (n + 3) + a005252 n) ∧
    (∀ k : ℕ, (iterMorph fB5 k [0]).length = a005252 (k + 3)) := by
  sorry

end BadkobehOchemB5Challenge
