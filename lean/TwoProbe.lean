import TwoMap
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}
variable (P : Epi K A B)

def enabled (u v : Key) : Prop := ∃ q, component P u v q ≠ 0

def quiet (u : Key) : Prop := ∀ v q, valX P u (privateY v q) = 0

def reads (u v : Key) : Prop := ∃ e : Equiv.Perm K, e 0 = 0 ∧
  ∀ x, valX P u x = e (wt A v x.a)

theorem any_enabled (u : Key) : ∃ v, enabled P u v := by
  obtain ⟨F,hf⟩ := gamma_window P u
  obtain ⟨z,hz⟩ := onto_gamma P u (fun _ => 1)
  by_contra g
  have h : ∀ v ∈ F, component P u v (z v) = 0 :=
    fun v _ => by_contra fun hv => g ⟨v,z v,hv⟩
  rw [hf,Finset.sum_eq_zero h] at hz
  have hh : (0:K) = 1 := congrFun hz (pos u)
  exact zero_ne_one hh

section
variable [Fintype K]

theorem big_quiet (h : 1 < width u) : quiet P u := by
  intro v q
  by_contra e
  let a := valX P u (privateY v q)
  let f : K → Vec K u := fun t => a⁻¹ • (-(component P u v (t • q)))
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨x,g,j⟩ := onto_pair P u 0 r
    refine ⟨wt A v x.a,?_⟩
    dsimp only [f,a]
    rw [probe_map,g,j,zero_smul,zero_sub,neg_neg,inv_smul_smul₀ e]
  have bound := Fintype.card_le_of_surjective f hs
  unfold Vec at bound
  rw [Fintype.card_fun,Fintype.card_fin] at bound
  have hh := Nat.pow_lt_pow_right (Fintype.one_lt_card (α:=K)) h
  rw [pow_one] at hh
  exact (not_le_of_gt hh) bound

theorem read_of_enabled (h : quiet P u) (g : enabled P u v) : reads P u v := by
  obtain ⟨q,hq⟩ := g
  have e := probe_map P u v q (mark K v)
  rw [show wt A v (mark K v).a = 1 from wt_one _ _,one_smul,h v q,zero_smul,sub_zero] at e
  have hn : valY P u (privateY v q) ≠ 0 := by
    intro hh
    rw [hh,smul_zero] at e
    exact hq e
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change valY P u (privateY v q) j ≠ 0 at hj
  let f : K → K := fun t => component P u v (t • q) j / valY P u (privateY v q) j
  have read (x : Point K) : valX P u x = f (wt A v x.a) := by
    apply Eq.symm
    apply (div_eq_iff hj).mpr
    rw [probe_map,h v q,zero_smul,sub_zero]
    rfl
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨x,g,_⟩ := onto_pair P u c 0
    exact ⟨_,(read x).symm.trans g⟩
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,?_,read⟩
  change f 0 = 0
  simp [f]

end

theorem read_zero (h : reads P u v) (x : Point K) :
    valX P u x = 0 ↔ wt A v x.a = 0 := by
  obtain ⟨e,h₀,g⟩ := h
  rw [g]
  exact ⟨fun j => e.injective (j.trans h₀.symm),fun j => j.symm ▸ h₀⟩

theorem read_unique (h : reads P u v) (g : reads P u w) : v = w := by
  apply bits_inj A
  ext i
  let x : Point K := ⟨Pi.single i 1,0,0⟩
  rw [← wt_ne (K:=K) A v i,← wt_ne (K:=K) A w i]
  exact not_congr ((read_zero P h x).symm.trans (read_zero P g x))

theorem distinguish (v : Key) {u w : Key} (h : reads P u v) (g : reads P w v) : u = w := by
  apply bits_inj B
  ext i
  obtain ⟨x,e⟩ := P.onto ⟨Pi.single i 1,0,0⟩
  have test := (read_zero P h x).trans (read_zero P g x).symm
  unfold valX at test
  rw [e] at test
  rw [← wt_ne (K:=K) B u i,← wt_ne (K:=K) B w i]
  exact not_congr test

end TwoStep

#print axioms TwoStep.any_enabled
#print axioms TwoStep.big_quiet
#print axioms TwoStep.read_of_enabled
#print axioms TwoStep.read_zero
#print axioms TwoStep.read_unique
#print axioms TwoStep.distinguish
