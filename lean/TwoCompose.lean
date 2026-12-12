import TwoOnto
import TwoProject
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

variable [Fintype K]

theorem a_zero (i : Vertex) (x : Point K) :
    (P.fn x).a i = 0 ↔ x.a (along (vertex P) i) = 0 := by
  simpa only [index_atom,valX,wt_atom] using read_zero P (chosen P (.atom i)) x

theorem vertex_comp {C : Graph} (Q : Epi K B C) (R : Epi K A C)
    (h : ∀ x, R.fn x = Q.fn (P.fn x)) :
    vertex R = vertex P ∘ vertex Q := by
  funext i
  let j := vertex P (vertex Q i)
  let x := test K (some j)
  have ht : (R.fn x).a (some i) ≠ 0 := by
    rw [Ne,h,a_zero,a_zero]
    change (Pi.single (some j) (1:K) : Base K) (some j) ≠ 0
    simp
  exact Option.some.inj ((test_supp R (some j) (some i)).mp ht)

theorem vertex_project {f : ℕ → ℕ} (hf : Induced A B f) (h : P.fn = project hf) :
    vertex P = f := by
  funext i
  have ht : (P.fn (test K (some (f i)))).a (some i) ≠ 0 := by
    rw [h]
    change (Pi.single (some (f i)) (1:K) : Base K) (some (f i)) ≠ 0
    simp
  exact Option.some.inj ((test_supp P _ (some i)).mp ht)

end TwoStep

#print axioms TwoStep.a_zero
#print axioms TwoStep.vertex_comp
#print axioms TwoStep.vertex_project
