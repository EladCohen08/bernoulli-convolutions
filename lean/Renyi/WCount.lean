import Renyi.WPeak

/-! # A scale-independent gap gives a uniform counting estimate -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] {β ρ K : ℝ} {n : ℕ} {A : Alphabet α}

def Gap (A : Alphabet α) (β ρ : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x y : Word α n,
    β^n * |val A n β⁻¹ x - val A n β⁻¹ y| < ρ → val A n β⁻¹ x = val A n β⁻¹ y

lemma val_range (A : Alphabet α) (hb : 1 < β) {n : ℕ} (x : Word α n) :
    |val A n β⁻¹ x| ≤ 1/(1-β⁻¹) := by
  have he := block_bound A hb n x
  have hl := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  rw [block,abs_mul,abs_of_pos (amp_pos hb),amp] at he
  rw [le_div_iff₀ hl]
  linarith

lemma Gap.count (h : Gap A β ρ) (hb : 1 < β) (hr : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ((Renyi.atoms A β⁻¹ n).card : ℝ) ≤ K*β^n := by
  let B := 1/(1-β⁻¹)
  have hp : 0 < β := by linarith
  have hx : 0 < B := one_div_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb))
  refine ⟨2*B/ρ+3,by positivity,fun n => ?_⟩
  let f (t : ℝ) := ⌊β^n*t/ρ⌋
  have he (s t : ℝ) (h' : f s = f t) : β^n*|s-t| < ρ := by
    have hs := Int.lt_floor_add_one (β^n*s/ρ)
    have ht := Int.lt_floor_add_one (β^n*t/ρ)
    unfold f at h'
    rw [h'] at hs
    have hl := Int.floor_le (β^n*s/ρ)
    rw [h'] at hl
    rw [← abs_of_pos (pow_pos hp n),← abs_mul,abs_lt]
    constructor <;> linarith [(le_div_iff₀ hr).mp hl,
      (le_div_iff₀ hr).mp (Int.floor_le (β^n*t/ρ)),
      (div_lt_iff₀ hr).mp hs,(div_lt_iff₀ hr).mp ht]
  have hi : Set.InjOn f (Renyi.atoms A β⁻¹ n) := by
    intro s hs t ht e
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨y,_,rfl⟩ := mem_image.mp ht
    exact h n x y (he _ _ e)
  rw [← card_image_of_injOn hi]
  refine le_trans (neighbors (z := 0) (R := β^n*B/ρ+1) (by positivity) ?_) ?_
  swap
  · have h1 := one_le_pow₀ hb.le (n := n)
    linarith only [h1, show β^n*B/ρ = B/ρ*β^n by ring,show 2*B/ρ = 2*(B/ρ) by ring,
      show (2*B/ρ) * β^n = 2*(β^n*B/ρ) by ring]
  intro i hi'
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi'
  obtain ⟨x,_,rfl⟩ := mem_image.mp ht
  let u := β^n*val A n β⁻¹ x/ρ
  have hv : |u| ≤ β^n*B/ρ := by
    unfold u
    rw [abs_div,abs_mul,abs_of_pos hr,abs_of_pos (pow_pos hp n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (val_range A hb x)
      (by positivity)) hr.le
  change |(⌊u⌋:ℝ)-0| ≤ _
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2,Int.floor_le u,Int.lt_floor_add_one u]

lemma Size.collision_lower (h : Size A β K) (n : ℕ) :
    1 ≤ K*β^n * collision A β⁻¹ n 0 := by
  have he := en_lower (wordLaw A n) (val A n β⁻¹) (by norm_num : (1:ℝ) < 2) (h.count n)
  rw [exact_collision,← exact_en]
  norm_num at he
  exact he

end
end Astra.Spacing
