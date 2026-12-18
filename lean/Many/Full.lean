import Many.Variational
import Overlap.Full

open MeasureTheory Filter Topology Real Finset
open scoped Classical ENNReal
namespace Astra.Many
open Information
open Overlap (observed excluded_budget volume_affine)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ}

open Metric
variable {B : ℝ}
lemma coding (hl : 1/2 < lam) (hu : lam < 1) (hB : B = 1/(1-lam))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 B) :
    ∃ u : Word α n, ∃ y ∈ Set.Ioo 0 B, x = extend A lam n y u := by
  have h0 : 0 < lam := by linarith
  have h1 : 1 < B := by rw [hB,lt_div_iff₀ (by linarith)]; linarith
  have h2 : lam*B = B-1 := by rw [hB]; field_simp; ring
  have h3 : 1 < lam*B := by rw [hB,← mul_div_assoc,lt_div_iff₀ (by linarith)]; linarith
  induction n generalizing x with
  | zero => exact ⟨fun _ => A.left,x,hx,by simp [extend,val]⟩
  | succ n ih =>
    rw [Nat.add_comm n 1]
    obtain ⟨i,z,hz,he⟩ : ∃ i : Word α 1, ∃ z ∈ Set.Ioo 0 B, x = val A 1 lam i + lam * z := by
      obtain ⟨hx,hx'⟩ := hx
      by_cases h : x ≤ 1
      · exact ⟨fun _ => A.left,x/lam,⟨by positivity,(div_lt_iff₀ h0).mpr (by nlinarith)⟩,
          by simp [val,term,A.zero,mul_div_cancel₀ _ h0.ne']⟩
      · refine ⟨fun _ => A.right,(x-1)/lam,⟨div_pos (by linarith) h0,
          (div_lt_iff₀ h0).mpr (by nlinarith)⟩,?_⟩
        simp [val,term,A.one,mul_div_cancel₀ _ h0.ne']
    obtain ⟨u,y,hy,hy'⟩ := ih hz
    exact ⟨Fin.append i u,y,hy,by rw [extend_append,pow_one,← hy',he]⟩


variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma full_branch (hl : 0 < lam) (hu : lam < 1)
    {E : Set ℝ} (hE : MeasurableSet E) (h : ∀ᵐ x ∂law A lam, x ∈ E)
    (n : ℕ) (u : Word α n) : ∀ᵐ y ∂law A lam, extend A lam n y u ∈ E := by
  let F := Eᶜ.indicator (fun _ => (1:ℝ))
  have hf : BM F := by
    refine ⟨measurable_const.indicator hE.compl,1,fun x => ?_⟩
    simp only [F,Set.indicator]
    split <;> simp
  have hzero : (∫ y, meanAt A lam n y F ∂law A lam) = 0 := by
    rw [stationary A hl hu n hf]
    have he : F =ᵐ[law A lam] 0 := by
      filter_upwards [h] with x hx
      simp [F,hx]
    simp [integral_congr_ae he]
  have hn (y) (i : Word α n) (_ : i ∈ univ) : 0 ≤ (letters A n).wt i * F (extend A lam n y i) := by
    apply mul_nonneg (positive ..).le
    unfold F
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have he := (integral_eq_zero_iff_of_nonneg (fun y => sum_nonneg (hn y))
      ((hf.means A lam n).integrable (law A lam))).mp hzero
  filter_upwards [he] with y hy
  by_contra he'
  have hle := single_le_sum (hn y) (mem_univ u)
  change ∑ i, (letters A n).wt i * F (extend A lam n y i) = 0 at hy
  rw [hy] at hle
  simp [F,he',(positive A n u).not_ge] at hle

theorem full_interval (hl : 1/2 < lam) (hu : lam < 1)
    (hac : law A lam ≪ volume)
    {E : Set ℝ} (hE : MeasurableSet E) (h : ∀ᵐ x ∂law A lam, x ∈ E) :
    ∀ᵐ x ∂volume, x ∈ Set.Ioo 0 (1/(1-lam)) → x ∈ E := by
  let B := 1/(1-lam)
  have hB : 0 < B := one_div_pos.mpr (by linarith)
  have h0 : 0 < lam := by linarith
  let K := {y | |y| ≤ B ∧ ∀ n (u : Word α n), extend A lam n y u ∈ E}
  have hK : 0 < volume K := by
    have hK' : ∀ᵐ y ∂law A lam, y ∈ K :=
      (support_bound A h0 hu).and
        (ae_all_iff.mpr fun n => ae_all_iff.mpr fun u => full_branch A h0 hu hE h n u)
    by_contra! he

    have he' := hac (nonpos_iff_eq_zero.mp he)
    obtain ⟨y,hy,hn⟩ := (hK'.and (ae_iff.mpr (by simpa using he') :
        ∀ᵐ y ∂law A lam, y ∉ K)).exists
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
  obtain ⟨u,y,hy,hey⟩ := coding A hl hu rfl n hxi
  have hsub : K ⊆ (fun t => val A n lam u + lam^n*t) ⁻¹' (closedBall x (r n) ∩ E) := by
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
end Astra.Many
#print axioms Astra.Many.full_interval
