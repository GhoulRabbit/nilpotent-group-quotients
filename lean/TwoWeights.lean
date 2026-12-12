import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
open Set
namespace TwoStep
variable {K : Type*} [Field K]

/-! One anchor, countably many vertices and one block per unordered pair. -/
abbrev Vertex := Option ℕ
abbrev Graph := ℕ → ℕ → Bool

inductive Key
  | atom (i : Vertex)
  | pair (i j : ℕ) (lt : i < j)
  deriving DecidableEq

def width : Key → ℕ
  | .atom none => 4
  | .atom (some _) => 3
  | .pair _ _ _ => 1

def pos (u : Key) : Fin (width u) :=
  ⟨0,by cases u with
        | atom i => cases i <;> simp [width]
        | pair => simp [width]⟩

def bits (A : Graph) : Key → Finset Vertex
  | .atom i => {i}
  | .pair i j _ => if A i j then {some i,some j} else {none,some i,some j}

def first (u : Key) : Vertex :=
  match u with
  | .atom i => i
  | .pair i _ _ => some i

theorem first_mem (A : Graph) (u : Key) : first u ∈ bits A u := by
  cases u with
  | atom => simp [first,bits]
  | pair i j _ => cases h : A i j <;> simp [first,bits,h]

theorem pair_vertex (A : Graph) (i j : ℕ) (h : i < j) (t : ℕ) :
    some t ∈ bits A (.pair i j h) ↔ t = i ∨ t = j := by
  cases e : A i j <;> simp [bits,e]

theorem pair_anchor (A : Graph) (i j : ℕ) (h : i < j) :
    none ∈ bits A (.pair i j h) ↔ A i j = false := by
  cases e : A i j <;> simp [bits,e]

theorem two_vertices (A : Graph) {i j : ℕ} (h : i < j) (k : Vertex) :
    bits A (.pair i j h) ≠ bits A (.atom k) := by
  intro e
  have hi := (pair_vertex A i j h i).mpr (Or.inl rfl)
  have hj := (pair_vertex A i j h j).mpr (Or.inr rfl)
  rw [e] at hi hj
  simp only [bits,Finset.mem_singleton] at hi hj
  exact h.ne (Option.some.inj (hi.trans hj.symm))

theorem bits_inj (A : Graph) : Function.Injective (bits A) := by
  intro u v e
  cases u with
  | atom x =>
    cases v with
    | atom y => simp [bits] at e;rw [e]
    | pair _ _ h => exact (two_vertices A h x e.symm).elim
  | pair i j h =>
    cases v with
    | atom y => exact (two_vertices A h y e).elim
    | pair k l g =>
      have t (z : ℕ) : z = i ∨ z = j ↔ z = k ∨ z = l := by
        rw [← pair_vertex A i j h,← pair_vertex A k l g,e]
      have a := (t i).mp (Or.inl rfl)
      have b := (t j).mp (Or.inr rfl)
      have f : i = k := by omega
      have f' : j = l := by omega
      subst k; subst l; rfl

abbrev Base (K : Type*) := Vertex → K
abbrev Vec (K : Type*) (u : Key) := Fin (width u) → K
abbrev Data (K : Type*) := ∀ u : Key, Vec K u

def wt (A : Graph) (u : Key) (x : Base K) : K := ∑ i ∈ bits A u, x i

@[simp] theorem wt_atom (A : Graph) (i : Vertex) (x : Base K) : wt A (.atom i) x = x i :=
  Finset.sum_singleton _ _

@[simp] theorem wt_zero (A : Graph) (u : Key) : wt A u (0 : Base K) = 0 := by simp [wt]

theorem wt_add (A : Graph) (u : Key) (x y : Base K) : wt A u (x+y) = wt A u x + wt A u y :=
  Finset.sum_add_distrib

theorem wt_unit (A : Graph) (u : Key) (i : Vertex) (a : K) :
    wt A u (Pi.single i a) = if i ∈ bits A u then a else 0 :=
  Finset.sum_pi_single' _ _ _

theorem wt_ne (A : Graph) (u : Key) (i : Vertex) :
    wt A u (Pi.single i (1:K)) ≠ 0 ↔ i ∈ bits A u := by
  rw [wt_unit]
  split <;> simp_all

def unitX (K : Type*) [Field K] (u : Key) : Base K := Pi.single (first u) 1

@[simp] theorem wt_one (A : Graph) (u : Key) : wt A u (unitX K u) = 1 := by
  rw [unitX,wt_unit,if_pos (first_mem A u)]

end TwoStep

#print axioms TwoStep.first_mem
#print axioms TwoStep.pair_vertex
#print axioms TwoStep.pair_anchor
#print axioms TwoStep.two_vertices
#print axioms TwoStep.bits_inj
#print axioms TwoStep.wt_atom
#print axioms TwoStep.wt_zero
#print axioms TwoStep.wt_add
#print axioms TwoStep.wt_unit
#print axioms TwoStep.wt_ne
#print axioms TwoStep.wt_one
