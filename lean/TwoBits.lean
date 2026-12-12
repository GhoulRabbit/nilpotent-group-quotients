import TwoChoose
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

variable [Fintype K]

def test (K : Type*) [Field K] (i : Vertex) : Point K := ⟨Pi.single i 1,0,0⟩

theorem test_supp (i j : Vertex) :
    (P.fn (test K i)).a j ≠ 0 ↔ along (vertex P) j = i := by
  have e := not_congr (read_zero P (chosen P (.atom j)) (test K i))
  rw [index_atom, valX, wt_atom] at e
  refine e.trans ?_
  change wt A (.atom (along (vertex P) j)) (Pi.single i (1:K)) ≠ 0 ↔ _
  rw [wt_ne, bits, Finset.mem_singleton, eq_comm]

theorem weight_supp (u : Key) (i : Vertex) :
    valX P u (test K i) ≠ 0 ↔ i ∈ (bits B u).image (along (vertex P)) := by
  rw [Finset.mem_image]
  unfold valX wt
  constructor
  · intro h
    by_contra g
    exact h (Finset.sum_eq_zero fun j hj => by_contra fun e => g ⟨j,hj,(test_supp P i j).mp e⟩)
  · rintro ⟨j,hj,rfl⟩
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact (test_supp P _ _).mpr rfl
    · intro k _ e
      by_contra g
      exact e (along_inj P ((test_supp P _ _).mp g))

theorem index_bits (u : Key) :
    bits A (index P u) = (bits B u).image (along (vertex P)) := by
  ext i
  rw [← weight_supp,← wt_ne (K:=K)]
  exact (not_congr (read_zero P (chosen P u) (test K i))).symm

theorem bit_along (u : Key) (i : Vertex) :
    along (vertex P) i ∈ bits A (index P u) ↔ i ∈ bits B u := by
  rw [index_bits]
  rw [Finset.mem_image]
  exact ⟨fun ⟨j,h,e⟩ => along_inj P e ▸ h,fun h => ⟨i,h,rfl⟩⟩

theorem endpoints {i j : ℕ} (h : i < j) :
    ∃ k l, ∃ g : k < l, index P (.pair i j h) = .pair k l g ∧
      k = min (vertex P i) (vertex P j) ∧ l = max (vertex P i) (vertex P j) ∧
      A k l = B i j := by
  have hi : some (vertex P i) ∈ bits A (index P (.pair i j h)) :=
    (bit_along P _ (some i)).mpr ((pair_vertex B i j h i).mpr (Or.inl rfl))
  have hj : some (vertex P j) ∈ bits A (index P (.pair i j h)) :=
    (bit_along P _ (some j)).mpr ((pair_vertex B i j h j).mpr (Or.inr rfl))
  have hn : none ∈ bits A (index P (.pair i j h)) ↔ B i j = false :=
    (bit_along P _ none).trans (pair_anchor B i j h)
  have ne : vertex P i ≠ vertex P j := fun e => h.ne (vertex_inj P e)
  cases he : index P (.pair i j h) with
  | atom a =>
    rw [he,bits,Finset.mem_singleton] at hi hj
    exact (ne (Option.some.inj (hi.trans hj.symm))).elim
  | pair k l g =>
    rw [he,pair_vertex] at hi hj
    rw [he,pair_anchor] at hn
    exact ⟨k,l,g,rfl,by omega,by omega,by
      cases h₁ : A k l <;> cases h₂ : B i j <;> simp_all⟩

def Induced (A B : Graph) (f : ℕ → ℕ) : Prop := Function.Injective f ∧
  ∀ i j, i < j → A (min (f i) (f j)) (max (f i) (f j)) = B i j

theorem recovered : Induced A B (vertex P) := by
  refine ⟨vertex_inj P,fun i j h => ?_⟩
  obtain ⟨k,l,g,_,rfl,rfl,e⟩ := endpoints P h
  exact e

theorem width_eq (u : Key) : width (index P u) = width u := by
  cases u with
  | atom i => rw [index_atom]; cases i <;> rfl
  | pair i j h =>
    obtain ⟨k,l,g,e,_⟩ := endpoints P h
    rw [e];rfl

end TwoStep

#print axioms TwoStep.test_supp
#print axioms TwoStep.weight_supp
#print axioms TwoStep.index_bits
#print axioms TwoStep.bit_along
#print axioms TwoStep.endpoints
#print axioms TwoStep.recovered
#print axioms TwoStep.width_eq
