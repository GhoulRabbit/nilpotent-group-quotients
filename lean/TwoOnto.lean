import TwoRelabel
import TwoClosed
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

variable [Fintype K]

theorem along_surj {f : ℕ → ℕ} (h : Function.Surjective f) :
    Function.Surjective (along f) := by
  intro i
  cases i with
  | none => exact ⟨none,rfl⟩
  | some j =>
    obtain ⟨i,rfl⟩ := h j
    exact ⟨some i,rfl⟩

theorem index_surj (h : Function.Surjective (vertex P)) : Function.Surjective (index P) := by
  intro u
  cases u with
  | atom i =>
    obtain ⟨j,rfl⟩ := along_surj h i
    exact ⟨_,index_atom P j⟩
  | pair i j e =>
    obtain ⟨k,hk⟩ := h i
    obtain ⟨l,hl⟩ := h j
    have ne : k ≠ l := by rintro rfl;exact e.ne (hk.symm.trans hl)
    rcases lt_or_gt_of_ne ne with t|t
    · obtain ⟨a,b,r,f,g,s,_⟩ := endpoints P t
      rw [hk,hl,min_eq_left e.le] at g
      rw [hk,hl,max_eq_right e.le] at s
      subst a; subst b
      exact ⟨_,f⟩
    · obtain ⟨a,b,r,f,g,s,_⟩ := endpoints P t
      rw [hk,hl,min_eq_right e.le] at g
      rw [hk,hl,max_eq_left e.le] at s
      subst a; subst b
      exact ⟨_,f⟩

theorem selected_all (h : Function.Surjective (vertex P)) (x : Point K) : Selected P x := by
  unfold Selected Only
  rw [(along_surj h).range_eq,(index_surj P h).range_eq]
  simp

theorem epi_inj_iff : Function.Injective P.fn ↔ Function.Surjective (vertex P) := by
  constructor
  · intro h i
    let x := test K (some i)
    have e : liftPoint P (P.fn x) = x := h (lift_eq P _)
    have hc := (lift_selected P (P.fn x)).1
    rw [e] at hc
    have hm : some i ∈ range (along (vertex P)) := by
      by_contra hn
      have hz := hc (some i) hn
      simp [x,test] at hz
    obtain ⟨j,hj⟩ := hm
    cases j with
    | none => contradiction
    | some k => exact ⟨k,Option.some.inj hj⟩
  · intro h x y he
    exact inj_selected P (selected_all P h x) (selected_all P h y) he

end TwoStep

#print axioms TwoStep.along_surj
#print axioms TwoStep.index_surj
#print axioms TwoStep.selected_all
#print axioms TwoStep.epi_inj_iff
