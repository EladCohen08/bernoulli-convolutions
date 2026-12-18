import Renyi.MFJoin

/-! # Transfer large separated families to the original digit system -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val)
open Renyi (radius radius_pos)

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

/-- Exact prefixes whose tails cannot overlap, all with controlled original mass. -/
structure Family (a b : ℝ) (n : ℕ) (S : Finset ℝ) : Prop where
  separated : Separated S (8 * radius l n)
  count : exp (b*n) ≤ (S.card:ℝ)
  atom : ∀ z ∈ S, ∃ w : Word α n, val A n l w = z ∧
    exp (-a*n) ≤ (wordLaw A n).cell (val A n l) w

variable {l A} [MeasurableSpace α] [MeasurableSingletonClass α]
    {m : ℕ} (C : Grouping A l m) {a b : ℝ}

lemma return_family (hl : 0 < l) (hu : l < 1) (hm : 0 < m)
    {R : Law (Word α m)} (hr : R.Full)
    (hc : R.E ((wordLaw A m).info (val A m l)) < a*m)
    (hb : b*m < min (log (l^m)⁻¹) (Many.rate (Low.reweight C hr) (l^m))) :
    ∀ᶠ k in atTop, ∃ S : Finset ℝ, Family A l a b (m*k) S := by
  have hml := pow_pos hl m
  have hmu := pow_lt_one₀ hl.le hu hm.ne'
  let D := 8 * (1-l^m)/(C.b*(1-l))
  have hD : 0 < D := div_pos (mul_pos (by norm_num) (sub_pos.mpr hmu))
    (mul_pos C.pos (sub_pos.mpr hu))
  let B := Low.reweight C hr
  let f := (wordLaw A m).info (val A m l)
  have he : (single B).E f < a*m := hc
  filter_upwards [extract B f hml hmu hD (info_nonnegative _ (Free.full_word A _) _) he hb]
    with k hk
  obtain ⟨S,hS,hc',hh⟩ := hk
  let g := fun x => offset C k + C.b*x
  have hg : Function.Injective g :=
    fun x y h => mul_left_cancel₀ C.pos.ne' (add_left_cancel h)
  have hr' : C.b * (D*radius (l^m) k) = 8 * radius l (m*k) := by
    have h1 := sub_pos.mpr hu
    have h2 := sub_pos.mpr hmu
    have h3 := C.pos
    unfold D radius
    rw [pow_mul]
    field_simp
  refine ⟨S.image g,?_,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hy
    rw [← hr',Real.dist_eq]
    simp only [g,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos C.pos]
    have hs := hS u hu' v hv' (fun h => hne (congrArg g h))
    rw [Real.dist_eq] at hs
    exact mul_lt_mul_of_pos_left hs C.pos
  · rw [card_image_of_injective S hg,Nat.cast_mul,← mul_assoc]
    exact hc'
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨w,rfl,hw⟩ := hh x hx
  obtain ⟨y,hy,hy'⟩ := grouped_mass C w
  refine ⟨y,hy,le_trans (exp_le_exp.mpr ?_) hy'⟩
  rw [Nat.cast_mul]
  change total f w ≤ a*m*k at hw
  linarith

end
end Astra.Multifractal
