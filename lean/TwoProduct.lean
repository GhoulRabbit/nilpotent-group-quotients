import TwoWeights
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}

@[ext] structure Point (K : Type*) where
  a : Base K
  b : Data K
  c : Data K

def center (z : Data K) : Point K := ⟨0,0,z⟩
def privateY (u : Key) (q : Vec K u) : Point K := ⟨0,Pi.single u q,0⟩
def mark (K : Type*) [Field K] (u : Key) : Point K := ⟨unitX K u,0,0⟩

def times (A : Graph) (x y : Point K) : Point K :=
  ⟨x.a + y.a,x.b + y.b,x.c + y.c + fun u => wt A u x.a • y.b u⟩

def comm (A : Graph) (x y : Point K) : Data K :=
  fun u => wt A u x.a • y.b u - wt A u y.a • x.b u

@[simp] theorem times_center (A : Graph) (z : Data K) (x : Point K) :
    times A (center z) x = ⟨x.a,x.b,z+x.c⟩ := by
  ext <;> simp [times,center]

@[simp] theorem center_times (A : Graph) (x : Point K) (z : Data K) :
    times A x (center z) = ⟨x.a,x.b,z+x.c⟩ := by
  ext <;> simp [times,center,add_comm]

theorem times_assoc (A : Graph) (x y z : Point K) :
    times A (times A x y) z = times A x (times A y z) := by
  ext <;> simp [times,wt_add,add_assoc]
  ring

theorem commute (A : Graph) (x y : Point K) :
    times A x y = times A (center (comm A x y)) (times A y x) := by
  rw [times_center]
  ext <;> simp [times,comm,add_comm]
  ring

theorem comm_value (h : ∀ y, times A x y = times A y x) (y : Point K) : comm A x y = 0 := by
  have e := congrArg Point.c ((commute A x y).symm.trans (h y))
  rw [times_center] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

theorem probe (A : Graph) (x : Point K) (u : Key) (q : Vec K u) :
    comm A x (privateY u q) = Pi.single u (wt A u x.a • q) := by
  funext v
  by_cases e : v = u
  · subst v
    simp [comm,privateY]
  · simp [comm,privateY,Pi.single_eq_of_ne e]

theorem central (x : Point K) (h : ∀ y, times A x y = times A y x) :
    x = center x.c := by
  have ha : x.a = 0 := by
    funext i
    let u := Key.atom i
    have g := comm_value h (privateY u (fun _ => (1:K)))
    rw [probe] at g
    have j := congrFun (congrFun g u) (pos u)
    simpa [u] using j
  have hb : x.b = 0 := by
    funext i
    have e := congrFun (comm_value h (mark K i)) i
    simpa [comm,mark] using e
  exact Point.ext ha hb rfl

theorem probe_mark (A : Graph) (u : Key) (q : Vec K u) :
    comm A (mark K u) (privateY u q) = Pi.single u q := by
  rw [probe]
  simp [mark]

end TwoStep

#print axioms TwoStep.times_center
#print axioms TwoStep.center_times
#print axioms TwoStep.times_assoc
#print axioms TwoStep.commute
#print axioms TwoStep.comm_value
#print axioms TwoStep.probe
#print axioms TwoStep.central
#print axioms TwoStep.probe_mark
