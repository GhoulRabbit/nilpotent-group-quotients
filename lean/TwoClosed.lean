import TwoReturn
import TwoTopology
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}

variable [TopologicalSpace K]

theorem closed_only {ι X : Type*} [TopologicalSpace X] {β : ι → Type*} [∀ i, Zero (β i)]
    [∀ i, TopologicalSpace (β i)] [∀ i, T2Space (β i)] (T : Set ι)
    {f : X → ∀ i, β i} (h : Continuous f) : IsClosed {x | Only T (f x)} := by
  have e : {x | Only T (f x)} = ⋂ i : ↥(Tᶜ), {x | f x i = 0} :=
    Set.ext fun _ => ⟨fun a => mem_iInter.mpr fun i => a i i.property,
      fun a j hj => mem_iInter.mp a ⟨j,hj⟩⟩
  rw [e]
  exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i.val).comp h) continuous_const

variable [Fintype K] [DiscreteTopology K]

noncomputable def compactEpi (f : Point K → Point K) (hc : Continuous f)
    (hm : ∀ x y, f (times A x y) = times B (f x) (f y)) (ho : Function.Surjective f) :
    Epi K A B :=
  ⟨f,hm,ho,fun u => finite_reads _ ((continuous_apply u).comp
    (cont_c.comp (hc.comp cont_center)))⟩

variable (P : Epi K A B)

theorem closed_selected : IsClosed {x | Selected P x} :=
  (closed_only _ cont_a).inter ((closed_only _ cont_b).inter (closed_only _ cont_c))

noncomputable def selectedEquiv : {x // Selected P x} ≃ Point K where
  toFun x := P.fn x
  invFun y := ⟨liftPoint P y,lift_selected P y⟩
  left_inv x := Subtype.ext (lift_unique P x.val x.property)
  right_inv y := lift_eq P y

theorem cont_lift (hc : Continuous P.fn) : Continuous (liftPoint P) := by
  letI : CompactSpace {x // Selected P x} :=
    isCompact_iff_compactSpace.mp (closed_selected P).isCompact
  have h : Continuous (selectedEquiv P) := hc.comp continuous_subtype_val
  exact continuous_subtype_val.comp h.homeoOfEquivCompactToT2.symm.continuous

theorem compact_splitting (A B : Graph) (f : Point K → Point K) (hc : Continuous f)
    (hm : ∀ x y, f (times A x y) = times B (f x) (f y)) (ho : Function.Surjective f) :
    (∃ g, Induced A B g) ∧ ∃ s : Point K → Point K, Continuous s ∧
      (∀ y, f (s y) = y) ∧ ∀ y z, s (times B y z) = times A (s y) (s z) := by
  let Q := compactEpi f hc hm ho
  exact ⟨⟨_,recovered Q⟩,liftPoint Q,cont_lift Q hc,lift_eq Q,lift_times Q⟩

end TwoStep

#print axioms TwoStep.closed_only
#print axioms TwoStep.closed_selected
#print axioms TwoStep.cont_lift
#print axioms TwoStep.compact_splitting
