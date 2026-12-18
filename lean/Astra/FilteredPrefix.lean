import Astra.BandSupport

/-! # The L¹ bound after convolving with the unused digits -/
open MeasureTheory Real Filter
namespace Astra.Analysis
open Astra.Information
noncomputable section

theorem filtered_prefix {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : TestLaw} (hF : Atomic F) (h1 : F 1 = 1) {S r P Q : ℝ}
    (hs : 0 < S) (hr : 0 < r) (hrs : r ≤ S) (hp : 0 < P) (hc : Clipped F r S P Q)
    {B H V : ℝ} (hB : ∀ᵐ y ∂μ, |y| ≤ B) (hH : 0 < H) (hHS : H ≤ 2*S)
    (hv : 1 ≤ V) (he : SmallTail μ H r V) :
    mass (mix μ 1 H (smear F psi r)) ≤
      (2 * envelopeCost B + 1) * π / V * P + (1 + mass phi) * Q := by
  obtain ⟨u,v,hid,_,hvi,huc,hvc,hu,hvQ⟩ := hc
  let m := fun x => u x / smear F bell S x
  have hm : Measurable m := huc.measurable.div (smear_cont _ hF bell_cont _).measurable
  have hzero (x) (hz : smear F bell S x = 0) : u x = 0 := by
    have := hu x
    rw [hz,mul_zero] at this
    exact abs_nonpos_iff.mp this
  have hmask (x) : |m x| ≤ P := by
    unfold m
    rcases (smear_pos hF hs x).eq_or_lt with hz | hz
    · simpa [← hz] using hp.le
    rw [abs_div,abs_of_pos hz]
    exact (div_le_iff₀ hz).mpr (hu x)
  have hmu : (fun x => m x * smear F bell S x) = u := by
    ext x
    unfold m
    by_cases hz : smear F bell S x = 0
    · simp [hz,hzero x hz]
    exact div_mul_cancel₀ _ hz
  have hgood := masked hF hs hr hrs hp hm hmask hB hH hHS hv he
  dsimp only at hgood
  rw [hmu,h1,mul_one] at hgood
  have hf := signal_psi hF hr
  have hv' : Signal v := by
    obtain ⟨U,hU⟩ := hgood.1.bounded
    obtain ⟨T,hT⟩ := hf.bounded
    refine ⟨hvc.measurable,hvi,T+U,fun x => ?_⟩
    have hx : v x = smear F psi r x - u x := by rw [hid,Pi.add_apply]; ring
    rw [hx]
    exact (abs_sub _ _).trans (add_le_add (hT x) (hU x))
  have heq := high_preserves (μ := μ) hf (band_support hF hr) H
  have hid' : mass (mix μ 1 H (smear F psi r)) = mass (high μ H r (smear F psi r)) :=
    integral_congr_ae (heq.symm.mono fun _ h => congrArg abs h)
  rw [hid',hid,high_add hgood.1 hv']
  exact (mass_add (signal_high hgood.1 H r) (signal_high hv' H r)).trans
    (add_le_add hgood.2 ((high_mass hv' H r).trans (mul_le_mul_of_nonneg_left hvQ
      (add_nonneg zero_le_one (mass_nonneg _)))))

end
end Astra.Analysis
#print axioms Astra.Analysis.filtered_prefix
