import TwoSupport
import TwoTriangle
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}

theorem data_extend {g : Key → Key} (hg : Function.Injective g) (w : ∀ u, Vec K (g u)) :
    ∃ w' : Data K, ∀ u, w' (g u) = w u := by
  classical
  let w' : Data K := fun v => if e : ∃ u, g u = v then
    e.choose_spec ▸ w e.choose else 0
  refine ⟨w',fun u => ?_⟩
  dsimp [w']
  rw [dif_pos (show ∃ j, g j = g u from ⟨u,rfl⟩)]
  generalize_proofs e
  have ee : e.choose = u := hg e.choose_spec
  generalize e.choose = j at *
  subst j
  rfl

variable (P : Epi K A B)

variable [Fintype K]

theorem center_selected_onto (z : Data K) :
    ∃ d, Only (range (index P)) d ∧ (P.fn (center d)).c = z := by
  have hsur : ∀ u, ∃ w : Vec K (index P u), component P u (index P u) w = z u :=
    fun u => component_onto P u _
  choose w hw using hsur
  obtain ⟨d',hd⟩ := data_extend (index_inj P) w
  refine ⟨keep (range (index P)) d',keep_ok _ _,?_⟩
  funext u
  change gamma P u _ = z u
  rw [center_reads,keep_on,hd,hw]

theorem onto_selected (y : Point K) : ∃ x, Selected P x ∧ P.fn x = y := by
  obtain ⟨x,rfl⟩ := P.onto y
  have ha : (P.fn (cut P x)).a = (P.fn x).a := (val_a_iff P _ _).mpr (keep_on (along (vertex P)) x.a)
  have hb : (P.fn (cut P x)).b = (P.fn x).b := (val_b_iff P _ _ ha).mpr (keep_on (index P) x.b)
  obtain ⟨z,hz,e⟩ := center_selected_onto P ((P.fn x).c - (P.fn (cut P x)).c)
  refine ⟨times A (cut P x) (center z),selected_mul P (cut_selected P x)
    ⟨fun _ _ => rfl,fun _ _ => rfl,hz⟩,?_⟩
  rw [center_times,shift,e,sub_add_cancel,ha,hb]

theorem inj_selected {x y : Point K} (h : Selected P x) (g : Selected P y)
    (e : P.fn x = P.fn y) : x = y := by
  have ha := congrArg Point.a e
  have a := only_eq h.1 g.1 ((val_a_iff P x y).mp ha)
  have b := only_eq h.2.1 g.2.1 ((val_b_iff P x y ha).mp (congrArg Point.b e))
  let z := x.c - y.c
  have f := shift P y z
  rw [show z + y.c = x.c from sub_add_cancel _ _,←a,←b] at f
  have d : (P.fn (center z)).c = 0 :=
    add_right_cancel ((congrArg Point.c (f.symm.trans e)).trans (zero_add _).symm)
  refine Point.ext a b (only_eq h.2.2 g.2.2 ?_)
  intro u
  have eqz : gamma P u z = gamma P u 0 := (congrFun d u).trans (zero_gamma P u).symm
  exact sub_eq_zero.mp ((center_iff P u z 0).mp eqz)

end TwoStep

#print axioms TwoStep.data_extend
#print axioms TwoStep.center_selected_onto
#print axioms TwoStep.onto_selected
#print axioms TwoStep.inj_selected
