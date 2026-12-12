import TwoProduct
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}

/-- The quotient calculation for arbitrary products. On the center only
finite-coordinate dependence is required. -/
structure Epi (K : Type*) [Field K] (A B : Graph) where
  fn : Point K → Point K
  mul : ∀ x y, fn (times A x y) = times B (fn x) (fn y)
  onto : Function.Surjective fn
  loc : ∀ u, ∃ F : Finset Key, ∀ z z' : Data K, (∀ i ∈ F, z i = z' i) →
    (fn (center z)).c u = (fn (center z')).c u

variable (P : Epi K A B)

def gamma (u : Key) (z : Data K) : Vec K u := (P.fn (center z)).c u
def valX (u : Key) (x : Point K) : K := wt B u (P.fn x).a
def valY (u : Key) (x : Point K) : Vec K u := (P.fn x).b u

theorem on_center (z : Data K) : P.fn (center z) = center (P.fn (center z)).c := by
  apply central (A:=B)
  intro y
  obtain ⟨x,rfl⟩ := P.onto y
  rw [← P.mul,← P.mul,times_center,center_times]

theorem add_gamma (u : Key) (x y : Data K) :
    gamma P u (x+y) = gamma P u x + gamma P u y := by
  have e : center (x+y) = times A (center x) (center y) := (times_center A x (center y)).symm
  unfold gamma
  rw [e,P.mul]
  conv_lhs => rw [on_center P x,times_center]
  rfl

@[simp] theorem zero_gamma (u : Key) : gamma P u 0 = 0 := by
  have e := add_gamma P u 0 0
  rw [add_zero] at e
  exact add_left_cancel ((add_zero _).trans e) |>.symm

theorem pull_comm (x y : Point K) (u : Key) :
    gamma P u (comm A x y) = valX P u x • valY P u y - valX P u y • valY P u x := by
  have g := congrArg P.fn (commute A x y)
  rw [P.mul,P.mul,P.mul,on_center,times_center,commute B (P.fn x) (P.fn y),times_center] at g
  have e : comm B (P.fn x) (P.fn y) = (P.fn (center (comm A x y))).c :=
    add_right_cancel (congrArg Point.c g)
  exact congrFun e.symm u

def component (u v : Key) (q : Vec K v) : Vec K u := gamma P u (Pi.single v q)

@[simp] theorem component_zero (u v : Key) : component P u v 0 = 0 := by
  simp [component]

theorem probe_map (u v : Key) (q : Vec K v) (x : Point K) :
    component P u v (wt A v x.a • q) =
      valX P u x • valY P u (privateY v q) - valX P u (privateY v q) • valY P u x := by
  unfold component
  rw [← probe A x v q,pull_comm]

theorem onto_pair (u : Key) (c : K) (q : Vec K u) :
    ∃ x, valX P u x = c ∧ valY P u x = q := by
  obtain ⟨x,e⟩ := P.onto ⟨Pi.single (first u) c,Pi.single u q,0⟩
  refine ⟨x,?_,?_⟩
  · simp [valX,e,wt_unit,first_mem]
  · simp [valY,e]

theorem onto_gamma (u : Key) : Function.Surjective (gamma P u) := by
  intro q
  obtain ⟨x,g,_⟩ := onto_pair P u 1 0
  obtain ⟨y,h,r⟩ := onto_pair P u 0 q
  exact ⟨comm A x y,by rw [pull_comm,g,h,r,one_smul,zero_smul,sub_zero]⟩

theorem gamma_sum (u : Key) (T : Finset Key) (z : Data K) :
    gamma P u (∑ v ∈ T, (Pi.single v (z v) : Data K)) = ∑ v ∈ T, component P u v (z v) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,add_gamma,ih];rfl

theorem gamma_window (u : Key) : ∃ F : Finset Key, ∀ z : Data K,
    gamma P u z = ∑ v ∈ F, component P u v (z v) := by
  obtain ⟨F,h⟩ := P.loc u
  refine ⟨F,fun z => ?_⟩
  rw [← gamma_sum]
  apply h
  intro i hi
  have ind (T : Finset Key) :
      (∑ v ∈ T, (Pi.single v (z v) : Data K)) i = ∑ v ∈ T, (Pi.single v (z v) : Data K) i := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h,Pi.add_apply,ih]
  rw [ind,Finset.sum_eq_single i,Pi.single_eq_same]
  · exact fun j _ hn => Pi.single_eq_of_ne hn.symm _
  · exact fun hn => (hn hi).elim

end TwoStep

#print axioms TwoStep.on_center
#print axioms TwoStep.add_gamma
#print axioms TwoStep.zero_gamma
#print axioms TwoStep.pull_comm
#print axioms TwoStep.component_zero
#print axioms TwoStep.probe_map
#print axioms TwoStep.onto_pair
#print axioms TwoStep.onto_gamma
#print axioms TwoStep.gamma_sum
#print axioms TwoStep.gamma_window
