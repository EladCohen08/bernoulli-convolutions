import Overlap.Variational

/-! # Positivity of a density on the support interval
Every branch maps a common positive-length set into a given conull
set. This prevents the conull set from having density zero anywhere
in the interval. -/
open MeasureTheory Filter Topology Metric Real Finset
open scoped ENNReal
namespace Astra.Overlap
open Information Density
noncomputable section
variable {lam p B : ℝ}

lemma coding (hl : 1/2 < lam) (hu : lam < 1) (hB : B = 1/(1-lam))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 B) :
    ∃ u : Word n, ∃ y ∈ Set.Ioo 0 B, x = extend lam n y u := by
  have h0 : 0 < lam := by linarith
  have h1 : 1 < B := by rw [hB,lt_div_iff₀ (by linarith)]; linarith
  have h2 : lam*B = B-1 := by rw [hB]; field_simp; ring
  have h3 : 1 < lam*B := by rw [hB,← mul_div_assoc,lt_div_iff₀ (by linarith)]; linarith
  induction n generalizing x with
  | zero => exact ⟨fun _ => false,x,hx,by simp [extend,value]⟩
  | succ n ih =>
    rw [Nat.add_comm n 1]
    obtain ⟨i,z,hz,he⟩ : ∃ i : Word 1, ∃ z ∈ Set.Ioo 0 B, x = value 1 lam i + lam * z := by
      obtain ⟨hx,hx'⟩ := hx
      by_cases h : x ≤ 1
      · exact ⟨fun _ => false,x/lam,⟨by positivity,(div_lt_iff₀ h0).mpr (by nlinarith)⟩,
          by simp [value,Information.digits,dig,mul_div_cancel₀ _ h0.ne']⟩
      · refine ⟨fun _ => true,(x-1)/lam,⟨div_pos (by linarith) h0,
          (div_lt_iff₀ h0).mpr (by nlinarith)⟩,?_⟩
        simp [value,Information.digits,dig,mul_div_cancel₀ _ h0.ne']
    obtain ⟨u,y,hy,hy'⟩ := ih hz
    exact ⟨Fin.append i u,y,hy,by rw [extend_append,pow_one,← hy',he]⟩

lemma full_branch (hp : 0 < p) (hq : p < 1) (hl : 0 < lam) (hu : lam < 1)
    {E : Set ℝ} (hE : MeasurableSet E) (h : ∀ᵐ x ∂bernoulliConv lam p, x ∈ E)
    (n : ℕ) (u : Word n) : ∀ᵐ y ∂bernoulliConv lam p, extend lam n y u ∈ E := by
  let F := Eᶜ.indicator (fun _ => (1:ℝ))
  have hf : BM F := by
    refine ⟨measurable_const.indicator hE.compl,1,fun x => ?_⟩
    simp only [F,Set.indicator]
    split <;> simp
  have hzero : (∫ y, meanAt hp hq lam n y F ∂bernoulliConv lam p) = 0 := by
    rw [stationary hp hq hl hu n hf]
    have he : F =ᵐ[bernoulliConv lam p] 0 := by
      filter_upwards [h] with x hx
      simp [F,hx]
    simp [integral_congr_ae he]
  have hn (y) (i : Word n) (_ : i ∈ univ) : 0 ≤ (coin n p hp hq).wt i * F (extend lam n y i) := by
    apply mul_nonneg (positive ..).le
    unfold F
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have he := (integral_eq_zero_iff_of_nonneg (fun y => sum_nonneg (hn y))
      ((hf.means hp hq lam n).integrable (bernoulliConv lam p))).mp hzero
  filter_upwards [he] with y hy
  by_contra he'
  have hle := single_le_sum (hn y) (mem_univ u)
  change ∑ i, (coin n p hp hq).wt i * F (extend lam n y i) = 0 at hy
  rw [hy] at hle
  simp [F,he',(positive hp hq n u).not_ge] at hle

lemma volume_affine (b : ℝ) (hb : 0 < b) (c : ℝ) (S : Set ℝ) :
    volume ((fun x => c+b*x) ⁻¹' S) = ENNReal.ofReal b⁻¹ * volume S := by
  simp_rw [add_comm c]
  rw [show (fun x => b*x+c) ⁻¹' S = (fun x => b*x) ⁻¹' ((fun x => x+c) ⁻¹' S) from rfl,
    Real.volume_preimage_mul_left hb.ne',measure_preimage_add_right,abs_of_pos (by positivity)]

theorem full_interval (hp : 0 < p) (hq : p < 1) (hl : 1/2 < lam) (hu : lam < 1)
    (hac : bernoulliConv lam p ≪ volume)
    {E : Set ℝ} (hE : MeasurableSet E) (h : ∀ᵐ x ∂bernoulliConv lam p, x ∈ E) :
    ∀ᵐ x ∂volume, x ∈ Set.Ioo 0 (1/(1-lam)) → x ∈ E := by
  let B := 1/(1-lam)
  have hB : 0 < B := one_div_pos.mpr (by linarith)
  have h0 : 0 < lam := by linarith
  let K := {y | |y| ≤ B ∧ ∀ n (u : Word n), extend lam n y u ∈ E}
  have hK : 0 < volume K := by
    have hK' : ∀ᵐ y ∂bernoulliConv lam p, y ∈ K :=
      (Analysis.support_bound h0 hu p).and
        (ae_all_iff.mpr fun n => ae_all_iff.mpr fun u => full_branch hp hq h0 hu hE h n u)
    by_contra! he

    have he' := hac (nonpos_iff_eq_zero.mp he)
    obtain ⟨y,hy,hn⟩ := (hK'.and (ae_iff.mpr (by simpa using he') :
        ∀ᵐ y ∂bernoulliConv lam p, y ∉ K)).exists
    exact hn hy
  let ν := (volume : Measure ℝ).restrict E
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume,
    Measure.rnDeriv_restrict volume volume hE] with x hx he
  intro hxi
  by_contra hno
  have hz : ν.rnDeriv volume x = 0 := he.trans (Set.indicator_of_notMem hno _)
  rw [hz] at hx
  let r (n : ℕ) := 2*B*lam^n
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le hu).const_mul (2*B)
    · exact show 0 < 2*B*lam^n by positivity
  have ht := (ENNReal.continuous_const_mul (a := ENNReal.ofReal (4*B)) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp (hx.comp hr)
  rw [mul_zero] at ht
  apply hK.not_ge
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  obtain ⟨u,y,hy,hey⟩ := coding hl hu rfl n hxi
  have hsub : K ⊆ (fun t => value n lam u + lam^n*t) ⁻¹' (closedBall x (r n) ∩ E) := by
    rintro t ⟨ht,ht'⟩
    refine ⟨?_,ht' n u⟩
    simp only [mem_closedBall,Real.dist_eq,hey,extend,add_sub_add_left_eq_sub,← mul_sub,
      abs_mul,abs_of_pos (pow_pos h0 _)]
    unfold r
    rw [mul_comm (2*B)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (by
      rw [abs_of_pos hy.1]; linarith [hy.2])) (by positivity)
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_affine _ (pow_pos h0 _),← Measure.restrict_apply measurableSet_closedBall]
  simp only [Function.comp_apply,Real.volume_closedBall,ν]
  rw [div_eq_mul_inv,mul_left_comm,mul_comm (ENNReal.ofReal (lam^n)⁻¹),← ENNReal.ofReal_inv_of_pos
    (by unfold r; positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold r
  field_simp
  ring

end
end Astra.Overlap
#print axioms Astra.Overlap.full_interval
