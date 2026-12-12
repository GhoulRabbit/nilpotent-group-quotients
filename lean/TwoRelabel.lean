import TwoBits
open Set
namespace TwoStep
variable {K : Type*} [Field K]
variable {A B : Graph} {u v w : Key}

def route (f : ℕ → ℕ) (hf : Function.Injective f) : Key → Key
  | .atom i => .atom (along f i)
  | .pair i j h => .pair (min (f i) (f j)) (max (f i) (f j))
      (by have t := hf.ne h.ne; omega)

theorem route_width (f : ℕ → ℕ) (hf : Function.Injective f) (u : Key) :
    width (route f hf u) = width u := by
  cases u with
  | atom i => cases i <;> rfl
  | pair => rfl

theorem along_one {f : ℕ → ℕ} (hf : Function.Injective f) : Function.Injective (along f) := by
  intro i j h
  cases i <;> cases j <;> simp [along] at *
  exact hf h

variable {f : ℕ → ℕ} (hf : Induced A B f)
include hf

theorem route_bits (u : Key) :
    bits A (route f hf.1 u) = (bits B u).image (along f) := by
  cases u with
  | atom i => simp [route,bits]
  | pair i j h =>
    have e := hf.2 i j h
    have g := hf.1.ne h.ne
    simp only [route,bits,e,Finset.image_insert,Finset.image_singleton]
    cases he : B i j <;> simp only [Bool.false_eq_true,↓reduceIte,Finset.image_insert,
      Finset.image_singleton,along,Option.map_some,Option.map_none]
    all_goals rcases lt_or_gt_of_ne g with h₁|h₁
    all_goals first | rw [min_eq_left h₁.le,max_eq_right h₁.le]
                    | rw [min_eq_right h₁.le,max_eq_left h₁.le,Finset.pair_comm]
    all_goals rfl

theorem route_inj : Function.Injective (route f hf.1) := by
  intro v w h
  apply bits_inj B
  have t := congrArg (bits A) h
  rw [route_bits hf,route_bits hf] at t
  exact Finset.image_injective (along_one hf.1) t

theorem route_wt (u : Key) (a : Base K) :
    wt B u (a ∘ along f) = wt A (route f hf.1 u) a := by
  unfold wt
  rw [route_bits hf,Finset.sum_image (along_one hf.1).injOn]
  rfl

end TwoStep

#print axioms TwoStep.route_width
#print axioms TwoStep.along_one
#print axioms TwoStep.route_bits
#print axioms TwoStep.route_inj
#print axioms TwoStep.route_wt
