import TwoCompose
import TwoClosed
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}

variable [TopologicalSpace K]

/-!
A graph is coded by the Boolean values strictly above the diagonal.
The two copies of Point carry the laws times A and times B.
-/
def QuotientMap (A B : Graph) (f : Point K → Point K) : Prop :=
  Continuous f ∧ (∀ x y, f (times A x y) = times B (f x) (f y)) ∧ Function.Surjective f

def Returns (A B : Graph) (f s : Point K → Point K) : Prop :=
  Continuous s ∧ (∀ y, f (s y) = y) ∧ ∀ y z, s (times B y z) = times A (s y) (s z)

variable [Fintype K] [DiscreteTopology K]

theorem classification (K : Type*) [Field K] [Fintype K] [TopologicalSpace K]
    [DiscreteTopology K] (A B : Graph) :
    ((∃ g, Induced A B g) ↔ ∃ f : Point K → Point K, QuotientMap A B f) ∧
    (∀ f : Point K → Point K, QuotientMap A B f → ∃ s, Returns A B f s) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨g,hg⟩
    exact ⟨project hg,project_cont hg,project_mul hg,project_onto hg⟩
  · rintro ⟨f,hc,hm,ho⟩
    exact (compact_splitting A B f hc hm ho).1
  · rintro f ⟨hc,hm,ho⟩
    exact (compact_splitting A B f hc hm ho).2

theorem unique_selected (f : Point K → Point K) (h : QuotientMap A B f) :
    let P := compactEpi f h.1 h.2.1 h.2.2
    Induced A B (vertex P) ∧
      ∃! s, Returns A B f s ∧ range s = {x | Selected P x} := by
  let P := compactEpi f h.1 h.2.1 h.2.2
  refine ⟨recovered P,liftPoint P,⟨⟨cont_lift P h.1,lift_eq P,lift_times P⟩,lift_range P⟩,?_⟩
  rintro s ⟨hs,hr⟩
  funext x
  have g : Selected P (s x) := show s x ∈ {y | Selected P y} from hr ▸ mem_range_self x
  exact inj_selected P g (lift_selected P x) ((hs.2.1 x).trans (lift_eq P x).symm)


def Hopfian (K : Type*) [Field K] [TopologicalSpace K] (A : Graph) : Prop :=
  ∀ f : Point K → Point K, QuotientMap A A f → Function.Injective f

theorem hopficity (K : Type*) [Field K] [Fintype K] [TopologicalSpace K]
    [DiscreteTopology K] (A : Graph) :
    Hopfian K A ↔ ∀ g, Induced A A g → Function.Surjective g := by
  constructor
  · intro h g hg
    let P : Epi K A A := compactEpi (project hg) (project_cont hg)
      (project_mul hg) (project_onto hg)
    have e : Function.Injective P.fn := h (project hg)
      ⟨project_cont hg,project_mul hg,project_onto hg⟩
    have t := (epi_inj_iff P).mp e
    rw [vertex_project P hg rfl] at t
    exact t
  · rintro h f ⟨hc,hm,ho⟩
    let P := compactEpi f hc hm ho
    exact (epi_inj_iff P).mpr (h _ (recovered P))

end TwoStep

#print axioms TwoStep.classification
#print axioms TwoStep.unique_selected
#print axioms TwoStep.hopficity
