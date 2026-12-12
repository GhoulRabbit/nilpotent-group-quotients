import TwoProbe
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

variable [Fintype K]

theorem atom_reads (i : Vertex) : ∃ v, reads P (.atom i) v := by
  obtain ⟨v,hv⟩ := any_enabled P (.atom i)
  have h : 1 < width (.atom i) := by cases i <;> simp [width]
  exact ⟨v,read_of_enabled P (big_quiet P h) hv⟩

theorem quiet_all (u : Key) : quiet P u := by
  intro v q
  have base_zero : (P.fn (privateY v q)).a = 0 := by
    funext i
    obtain ⟨w,h⟩ := atom_reads P i
    have g := (read_zero P h (privateY v q)).mpr (by simp [privateY])
    simpa [valX] using g
  rw [valX,base_zero,wt_zero]

theorem all_reads (u : Key) : ∃ v, reads P u v := by
  obtain ⟨v,hv⟩ := any_enabled P u
  exact ⟨v,read_of_enabled P (quiet_all P u) hv⟩

noncomputable def index (u : Key) := Classical.choose (all_reads P u)

theorem chosen (u : Key) : reads P u (index P u) := Classical.choose_spec (all_reads P u)

theorem index_inj : Function.Injective (index P) :=
  fun _ _ e => distinguish P _ (chosen P _) (e.symm ▸ chosen P _)

theorem other_zero (hne : v ≠ index P u) (q : Vec K v) : component P u v q = 0 := by
  by_contra h
  exact hne (read_unique P (read_of_enabled P (quiet_all P u) ⟨q,h⟩) (chosen P u))

theorem center_reads (u : Key) (z : Data K) :
    gamma P u z = component P u (index P u) (z (index P u)) := by
  obtain ⟨F,h⟩ := gamma_window P u
  have inF : index P u ∈ F := by
    by_contra hn
    obtain ⟨y,hy⟩ := onto_gamma P u (fun _ => 1)
    rw [h,Finset.sum_eq_zero (fun i hi => other_zero P (by rintro rfl;exact hn hi) _)] at hy
    exact zero_ne_one (show (0:K) = 1 from congrFun hy (pos u))
  rw [h,Finset.sum_eq_single_of_mem (index P u) inF (fun _ _ hn => other_zero P hn _)]

theorem component_onto (u : Key) : Function.Surjective (component P u (index P u)) := by
  intro q
  obtain ⟨z,hz⟩ := onto_gamma P u q
  exact ⟨_,(center_reads P u z).symm.trans hz⟩

theorem width_le (u : Key) : width u ≤ width (index P u) := by
  have h := Fintype.card_le_of_surjective _ (component_onto P u)
  unfold Vec at h
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  by_contra! e
  exact (not_le_of_gt (Nat.pow_lt_pow_right (Fintype.one_lt_card (α:=K)) e)) h

theorem anchor_fixed : index P (.atom none) = .atom none := by
  have h := width_le P (.atom none)
  cases he : index P (.atom none) with
  | atom i => cases i <;> simp_all [width]
  | pair => simp [he,width] at h

theorem vertex_image (i : ℕ) : ∃ j, index P (.atom (some i)) = .atom (some j) := by
  have h := width_le P (.atom (some i))
  cases he : index P (.atom (some i)) with
  | atom k =>
    cases k with
    | none => have hh := index_inj P (he.trans (anchor_fixed P).symm); cases hh
    | some j => exact ⟨j,rfl⟩
  | pair => simp [he,width] at h

noncomputable def vertex (i : ℕ) := Classical.choose (vertex_image P i)

def along (f : ℕ → ℕ) : Vertex → Vertex := Option.map f

theorem index_atom (i : Vertex) : index P (.atom i) = .atom (along (vertex P) i) := by
  cases i with
  | none => exact anchor_fixed P
  | some i => exact Classical.choose_spec (vertex_image P i)

theorem along_inj : Function.Injective (along (vertex P)) := by
  intro i j e
  have hh := index_inj P ((index_atom P i).trans
    ((congrArg Key.atom e).trans (index_atom P j).symm))
  exact Key.atom.inj hh

theorem vertex_inj : Function.Injective (vertex P) := by
  intro i j e
  exact Option.some.inj (along_inj P (show along (vertex P) (some i) = along (vertex P) (some j) from congrArg some e))

end TwoStep

#print axioms TwoStep.atom_reads
#print axioms TwoStep.quiet_all
#print axioms TwoStep.all_reads
#print axioms TwoStep.chosen
#print axioms TwoStep.index_inj
#print axioms TwoStep.other_zero
#print axioms TwoStep.center_reads
#print axioms TwoStep.component_onto
#print axioms TwoStep.width_le
#print axioms TwoStep.anchor_fixed
#print axioms TwoStep.vertex_image
#print axioms TwoStep.index_atom
#print axioms TwoStep.along_inj
#print axioms TwoStep.vertex_inj
