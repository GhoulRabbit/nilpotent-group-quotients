import TwoProduct
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Bases
open Set
namespace TwoStep
variable {K : Type*}
variable {A B : Graph} {u v w : Key}

variable [TopologicalSpace K]

def coords (K : Type*) : Point K ≃ Base K × Data K × Data K :=
  ⟨fun p => (p.a,p.b,p.c),fun z => ⟨z.1,z.2.1,z.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : TopologicalSpace (Point K) :=
  TopologicalSpace.induced (coords K) inferInstance

def chart (K : Type*) [TopologicalSpace K] : Point K ≃ₜ Base K × Data K × Data K :=
  (coords K).toHomeomorphOfIsInducing ⟨rfl⟩

instance [T2Space K] : T2Space (Point K) := (chart K).symm.t2Space
instance [CompactSpace K] : CompactSpace (Point K) := (chart K).symm.compactSpace

theorem cont_a : Continuous (Point.a (K:=K)) := (chart K).continuous.fst
theorem cont_b : Continuous (Point.b (K:=K)) := (chart K).continuous.snd.fst
theorem cont_c : Continuous (Point.c (K:=K)) := (chart K).continuous.snd.snd

theorem cont_center [Field K] : Continuous (center (K:=K)) := by
  apply continuous_induced_rng.mpr
  exact continuous_const.prodMk (continuous_const.prodMk continuous_id)

theorem finite_reads {δ : Type*} [TopologicalSpace δ] [DiscreteTopology δ] [Fintype K]
    (f : Data K → δ) (hc : Continuous f) :
    ∃ s : Finset Key, ∀ z z' : Data K, (∀ i ∈ s, z i = z' i) → f z = f z' := by
  classical
  have loc (z : Data K) : ∃ s : Finset Key, ∃ U : ∀ i, Set (Vec K i),
      (∀ i ∈ s, IsOpen (U i) ∧ z i ∈ U i) ∧ (s:Set Key).pi U ⊆ f ⁻¹' {f z} :=
    isOpen_pi_iff.mp ((isOpen_discrete {f z}).preimage hc) z rfl
  choose s U ht he using loc
  let V (z : Data K) := (s z : Set Key).pi (U z)
  have hopen (z : Data K) : IsOpen (V z) :=
    isOpen_set_pi (s z).finite_toSet fun i hi => (ht z i hi).1
  have cover : univ ⊆ ⋃ z, V z :=
    fun z _ => mem_iUnion.mpr ⟨z,fun i hi => (ht z i hi).2⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover V hopen cover
  refine ⟨T.biUnion s,fun x y h => ?_⟩
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  have hy : y ∈ V z := by
    intro i hi
    rw [← h i (Finset.mem_biUnion.mpr ⟨z,hz,hi⟩)]
    exact hx i hi
  exact (show f x = f z from he z hx).trans (show f y = f z from he z hy).symm

end TwoStep

#print axioms TwoStep.cont_a
#print axioms TwoStep.cont_b
#print axioms TwoStep.cont_c
#print axioms TwoStep.cont_center
#print axioms TwoStep.finite_reads
