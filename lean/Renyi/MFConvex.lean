import Renyi.MFPublic
import Renyi.FiniteSpectrum

/-! # Convexity of the pressure of exact sums, including the Shannon tangent -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet val)

variable {Ω I : Type} [Fintype Ω] {P : Law Ω} (hp : P.Full) (c : Ω → I)

include hp in
lemma log_en_convex : ConvexOn ℝ (Set.Ici 0) (fun q => log (en P c q)) := by
  refine ⟨convex_Ici _,?_⟩
  intro r hr s hs u v hu hv he
  simp only [smul_eq_mul] at he ⊢
  let t := u*r+v*s
  let R := Low.tilt hp c t
  have hR : R.Full := Low.tilt_full hp c t
  have h₁ := mul_le_mul_of_nonneg_left (Low.variational hR hp c hr) hu
  have h₂ := mul_le_mul_of_nonneg_left (Low.variational hR hp c hs) hv
  change log (en P c t) ≤ _
  rw [← Low.tilt_eq hp c t]
  change (1-t)*R.H c-t*Low.cost R P ≤ _
  unfold t
  linarith only [h₁,h₂,congrArg (fun y => y*R.H c) he]

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

lemma free_convex : ConvexOn ℝ (Set.Ici 0) (freeEnergy A l) := by
  refine ⟨convex_Ici _,?_⟩
  intro r hr s hs u v hu hv he
  have ht := (convex_Ici (0:ℝ)) hr hs hu hv he
  simp only [smul_eq_mul] at ht ⊢
  refine le_of_tendsto_of_tendsto' (freeBlock_limit A l _ ht)
    (((freeBlock_limit A l r hr).const_mul u).add ((freeBlock_limit A l s hs).const_mul v))
    (fun n => ?_)
  have hn := (log_en_convex (Free.full_word A n) (val A n l)).2 hr hs hu hv he
  simp only [smul_eq_mul] at hn
  unfold freeBlock
  simp only [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hn (by positivity)

lemma shannon_line (q : ℝ) (hq : 0 ≤ q) :
    (1-q)*Many.rate A l ≤ freeEnergy A l q := by
  refine le_of_tendsto_of_tendsto' ((Many.entropy_limit A l).const_mul (1-q))
    (freeBlock_limit A l q hq) (fun n => ?_)
  let R := wordLaw A n
  have hr : R.Full := Free.full_word A n
  have he : Low.cost R R = 0 := by
    unfold Low.cost
    simp only [div_self (hr _).ne',log_one,Law.const]
  have hn := Low.variational hr hr (val A n l) hq
  rw [he,mul_zero,sub_zero] at hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (by positivity)

lemma rates_antitone : AntitoneOn (fun t : ℝ => Low.rates A l (ENNReal.ofReal t))
    (Set.Ici 0) := by
  have he : Low.rates A l 1 = Many.rate A l := by simp [Low.rates]
  intro r hr s hs h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_cases h1 : r = 1
  · subst r
    simp only [ENNReal.ofReal_one,he]
    apply le_of_mul_le_mul_left _ (show 0 < s-1 by linarith)
    ·
      have := shannon_line A l s hs
      unfold freeEnergy at this
      linarith
  by_cases h2 : s = 1
  · subst s
    simp only [ENNReal.ofReal_one,he]
    exact le_of_mul_le_mul_left (shannon_line A l r hr) (by linarith : 0 < 1-r)
  have hslope (z : ℝ) (hz : z ≠ 1) :
      slope (freeEnergy A l) 1 z = -Low.rates A l (ENNReal.ofReal z) := by
    rw [slope_def_field,freeEnergy,freeEnergy,sub_self,zero_mul,sub_zero,
      div_eq_iff (sub_ne_zero.mpr hz)]
    ring
  have h' := (free_convex A l).slope_mono (show (1:ℝ) ∈ Set.Ici 0 by simp)
    ⟨hr,h1⟩ ⟨hs,h2⟩ h.le
  rwa [hslope _ h1,hslope _ h2,neg_le_neg_iff] at h'

end
end Astra.Multifractal
