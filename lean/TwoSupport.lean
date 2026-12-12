import TwoBits
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

variable [Fintype K]

def Only {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)]
    (T : Set ι) (d : ∀ i, β i) : Prop := ∀ i, i ∉ T → d i = 0

noncomputable def keep {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)]
    (T : Set ι) (d : ∀ i, β i) : ∀ i, β i := by
  classical
  exact fun i => if i ∈ T then d i else 0

theorem keep_ok {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)]
    (T : Set ι) (d : ∀ i, β i) : Only T (keep T d) := by
  intro i h
  simp [keep,h]

theorem keep_on {ι κ : Type*} {β : ι → Type*} [∀ i, Zero (β i)]
    (f : κ → ι) (d : ∀ i, β i) (j : κ) : keep (range f) d (f j) = d (f j) := by
  have h : f j ∈ range f := mem_range_self j
  simp [keep,h]

theorem only_eq {ι κ : Type*} {β : ι → Type*} [∀ i, Zero (β i)]
    {f : κ → ι} {d e : ∀ i, β i} (h : Only (range f) d) (g : Only (range f) e)
    (he : ∀ j, d (f j) = e (f j)) : d = e := by
  funext i
  by_cases hi : i ∈ range f
  · obtain ⟨j,rfl⟩ := hi
    exact he j
  · rw [h i hi,g i hi]

def Selected (x : Point K) : Prop := Only (range (along (vertex P))) x.a ∧
    Only (range (index P)) x.b ∧ Only (range (index P)) x.c

theorem selected_mul {x y : Point K} (hx : Selected P x) (hy : Selected P y) :
    Selected P (times A x y) := by
  refine ⟨fun i hi => ?_,fun u hu => ?_,fun u hu => ?_⟩
  · simp [times,hx.1 i hi,hy.1 i hi]
  · simp [times,hx.2.1 u hu,hy.2.1 u hu]
  · simp [times,hx.2.2 u hu,hy.2.2 u hu,hy.2.1 u hu]

noncomputable def cut (x : Point K) : Point K :=
  ⟨keep (range (along (vertex P))) x.a,keep (range (index P)) x.b,keep (range (index P)) x.c⟩

theorem cut_selected (x : Point K) : Selected P (cut P x) :=
  ⟨keep_ok _ _,keep_ok _ _,keep_ok _ _⟩

theorem cut_center (z : Data K) : Selected P (center (keep (range (index P)) z)) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,keep_ok _ _⟩

end TwoStep

#print axioms TwoStep.keep_ok
#print axioms TwoStep.keep_on
#print axioms TwoStep.only_eq
#print axioms TwoStep.selected_mul
#print axioms TwoStep.cut_selected
#print axioms TwoStep.cut_center
