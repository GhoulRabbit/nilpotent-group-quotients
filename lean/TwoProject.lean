import TwoRelabel
import TwoSelected
import TwoTopology
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}

variable {f : ℕ → ℕ} (hf : Induced A B f)

def selectData (d : Data K) : Data K :=
  fun u j => d (route f hf.1 u) (Fin.cast (route_width f hf.1 u).symm j)

def project (p : Point K) : Point K :=
  ⟨p.a ∘ along f,selectData hf p.b,selectData hf p.c⟩

theorem project_mul (x y : Point K) :
    project hf (times A x y) = times B (project hf x) (project hf y) := by
  refine Point.ext rfl rfl ?_
  funext u j
  simp only [project,times,Pi.add_apply,Pi.smul_apply,selectData,route_wt hf]

theorem selectData_onto : Function.Surjective (selectData (K:=K) hf) := by
  intro z
  obtain ⟨w,hw⟩ := data_extend (route_inj hf)
    (fun u j => z u (Fin.cast (route_width f hf.1 u) j))
  refine ⟨w,?_⟩
  funext u j
  rw [selectData,hw]
  rfl

theorem project_onto : Function.Surjective (project (K:=K) hf) := by
  intro y
  obtain ⟨b,hb⟩ := selectData_onto hf y.b
  obtain ⟨c,hc⟩ := selectData_onto hf y.c
  refine ⟨⟨Function.extend (along f) y.a (fun _ => 0),b,c⟩,Point.ext ?_ hb hc⟩
  funext i
  exact (along_one hf.1).extend_apply y.a (fun _ => 0) i

variable [TopologicalSpace K]

omit [Field K] in
theorem select_cont : Continuous (selectData (K:=K) hf) :=
  continuous_pi fun u => continuous_pi fun j =>
    (continuous_apply (Fin.cast (route_width f hf.1 u).symm j)).comp
      (continuous_apply (route f hf.1 u))

omit [Field K] in
theorem project_cont : Continuous (project (K:=K) hf) := by
  apply continuous_induced_rng.mpr
  have e : Continuous (fun x : Point K => x.a ∘ along f) :=
    continuous_pi fun i => (continuous_apply (along f i)).comp cont_a
  exact e.prodMk (((select_cont hf).comp cont_b).prodMk ((select_cont hf).comp cont_c))

end TwoStep

#print axioms TwoStep.project_mul
#print axioms TwoStep.selectData_onto
#print axioms TwoStep.project_onto
#print axioms TwoStep.select_cont
#print axioms TwoStep.project_cont
