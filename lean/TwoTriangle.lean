import TwoBits
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

theorem shift (x : Point K) (z : Data K) : P.fn ⟨x.a,x.b,z+x.c⟩ =
    ⟨(P.fn x).a,(P.fn x).b,(P.fn (center z)).c+(P.fn x).c⟩ := by
  rw [← times_center A z x,P.mul,on_center P z,times_center]; rfl

variable [Fintype K]

theorem inject_comp (u : Key) : Function.Injective (component P u (index P u)) := by
  have h : Fintype.card (Vec K (index P u)) = Fintype.card (Vec K u) := by
    unfold Vec
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,width_eq]
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨component_onto P u,h⟩).1

theorem center_iff (u : Key) (z z' : Data K) : gamma P u z = gamma P u z' ↔
    z (index P u) = z' (index P u) := by
  rw [center_reads,center_reads P u z']
  exact (inject_comp P u).eq_iff

theorem x_iff (u : Key) (x y : Point K) :
    valX P u x = valX P u y ↔ wt A (index P u) x.a = wt A (index P u) y.a := by
  obtain ⟨e,_,h⟩ := chosen P u
  rw [h,h]
  exact e.injective.eq_iff

theorem val_a_iff (x y : Point K) : (P.fn x).a = (P.fn y).a ↔
    ∀ i, x.a (along (vertex P) i) = y.a (along (vertex P) i) := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  simpa only [valX,wt_atom,index_atom] using x_iff P (.atom i) x y

theorem y_formula (u : Key) (x : Point K) :
    component P u (index P u) (x.b (index P u)) =
    valX P u (mark K (index P u)) • valY P u x -
      valX P u x • valY P u (mark K (index P u)) := by
  have h := pull_comm P (mark K (index P u)) x u
  rw [center_reads] at h
  simpa only [comm,mark,wt_one,one_smul,Pi.zero_apply,smul_zero,sub_zero] using h

theorem val_b_iff (x y : Point K) (h : (P.fn x).a = (P.fn y).a) :
    (P.fn x).b = (P.fn y).b ↔ ∀ u, x.b (index P u) = y.b (index P u) := by
  rw [funext_iff]
  apply forall_congr'
  intro u
  have e : valX P u x = valX P u y := congrArg (wt B u) h
  have hn : valX P u (mark K (index P u)) ≠ 0 := by
    rw [Ne,read_zero P (chosen P u)]
    simp [mark]
  rw [← (inject_comp P u).eq_iff,y_formula,y_formula P u y,e,sub_left_inj]
  exact ⟨fun hh => congrArg (_ • ·) hh,fun hh => by
    simpa only [valY, inv_smul_smul₀ hn] using congrArg (fun t => (valX P u (mark K (index P u)))⁻¹ • t) hh⟩

end TwoStep

#print axioms TwoStep.shift
#print axioms TwoStep.inject_comp
#print axioms TwoStep.center_iff
#print axioms TwoStep.x_iff
#print axioms TwoStep.val_a_iff
#print axioms TwoStep.y_formula
#print axioms TwoStep.val_b_iff
