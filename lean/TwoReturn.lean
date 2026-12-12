import TwoSelected
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

variable [Fintype K]

noncomputable def liftPoint (x : Point K) : Point K :=
  Classical.choose (onto_selected P x)

theorem lift_selected (x : Point K) : Selected P (liftPoint P x) :=
  (Classical.choose_spec (onto_selected P x)).1

@[simp] theorem lift_eq (x : Point K) : P.fn (liftPoint P x) = x :=
  (Classical.choose_spec (onto_selected P x)).2

theorem lift_times (x y : Point K) :
    liftPoint P (times B x y) = times A (liftPoint P x) (liftPoint P y) := by
  apply inj_selected P (lift_selected P _) (selected_mul P (lift_selected P _) (lift_selected P _))
  rw [lift_eq,P.mul,lift_eq,lift_eq]

theorem lift_unique (x : Point K) (h : Selected P x) :
    liftPoint P (P.fn x) = x :=
  inj_selected P (lift_selected P _) h (lift_eq P _)

theorem lift_range : range (liftPoint P) = {x | Selected P x} :=
  Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact lift_selected P y,
    fun h => ⟨_,lift_unique P x h⟩⟩

theorem canonical_splitting :
    Induced A B (vertex P) ∧
    ∃! s : Point K → Point K, (∀ y, Selected P (s y)) ∧
      (∀ y, P.fn (s y) = y) ∧ ∀ y z, s (times B y z) = times A (s y) (s z) := by
  refine ⟨recovered P,liftPoint P,⟨lift_selected P,lift_eq P,lift_times P⟩,?_⟩
  intro s hs
  funext x
  exact inj_selected P (hs.1 x) (lift_selected P x) ((hs.2.1 x).trans (lift_eq P x).symm)

end TwoStep

#print axioms TwoStep.lift_selected
#print axioms TwoStep.lift_eq
#print axioms TwoStep.lift_times
#print axioms TwoStep.lift_unique
#print axioms TwoStep.lift_range
#print axioms TwoStep.canonical_splitting
