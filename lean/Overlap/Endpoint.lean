import Overlap.Truncate
import Overlap.Persistent

/-! # Strict necessity from a persistent pair
The surplus times the block length dominates the common mass of the
two branches. All statements use the entropy of values. -/
open MeasureTheory Filter Topology Real Finset
namespace Astra.Overlap
open Information Density
noncomputable section
variable {lam p : ℝ} (hp : 0 < p) (hu : p < 1)
variable {m : ℕ} {f : ℝ → ℝ}

def remainder (lam : ℝ) (f : ℝ → ℝ) (u v : Word m) (x : ℝ) :=
  (∑ i : Word m, branch hp hu lam f i x) -
    min (branch hp hu lam f u x) (branch hp hu lam f v x)

private lemma bound (hl : 0 < lam) (hn : ∀ x, 0 ≤ f x) (u v : Word m) (x : ℝ) :
    0 ≤ f x * cost hp hu lam u v f x ∧
    f x * cost hp hu lam u v f x ≤ remainder hp hu lam f u v x := by
  refine ⟨mul_nonneg (hn x) (cost_bounds hp hu hl hn u v x).1,?_⟩
  by_cases h : f x = 0
  · rw [h,zero_mul]
    exact sub_nonneg.mpr ((min_le_left ..).trans
      (single_le_sum (fun i _ => branch_nonneg hp hu hl hn i x) (mem_univ _)))
  have he (i : Word m) : f x * test hp hu lam m f x i = branch hp hu lam f i x := by
    unfold test branch
    field_simp
  unfold cost remainder
  rw [mul_sub,mul_sum,mul_min_of_nonneg _ _ (hn x)]
  simp only [he,le_refl]

theorem rate_surplus (hl : 0 < lam) (hl' : lam < 1) (hac : bernoulliConv lam p ≪ volume)
    (hm : 0 < m) (u v : Word m) (he : ∀ n (x y : Word n),
      value m lam u + lam^m * value n lam x ≠ value m lam v + lam^m * value n lam y) :
    let f := fun x => ((bernoulliConv lam p).rnDeriv volume x).toReal
    (∫ x, min (branch hp hu lam f u x) (branch hp hu lam f v x)) ≤
      m * (rate hp hu lam - log lam⁻¹) := by
  intro f
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hn (x) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hi : Integrable f := Measure.integrable_toReal_rnDeriv
  have h1 : ∫ x, f x = 1 := (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
  let S := Set.Icc (-(1/(1-lam))) (1/(1-lam))
  have hS : MeasurableSet S := measurableSet_Icc
  have hs : ∀ᵐ x ∂bernoulliConv lam p, x ∈ S := by
    filter_upwards [Analysis.support_bound hl hl' p] with x hx
    exact abs_le.mp hx
  let μ := (volume : Measure ℝ).restrict S
  let : IsFiniteMeasure μ := by unfold μ S; infer_instance
  have hb := branch_int (m := m) hp hu hl hi
  have hsum : Integrable (fun x => ∑ i : Word m, branch hp hu lam f i x) :=
    integrable_finsetSum _ (fun i _ => hb i)
  have hm' : Integrable (fun x => min (branch hp hu lam f u x) (branch hp hu lam f v x)) :=
    (hb u).inf (hb v)
  have hrest : Integrable (remainder hp hu lam f u v) := hsum.sub hm'
  have hrest' (x) : 0 ≤ remainder hp hu lam f u v x :=
    (bound hp hu hl hn u v x).1.trans (bound hp hu hl hn u v x).2
  have hv : Integrable (fun x => f x * cost hp hu lam u v f x) := by
    refine hrest.mono' (by unfold cost test; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (bound hp hu hl hn u v x).1]
    exact (bound hp hu hl hn u v x).2
  have hlim : Tendsto
      (fun k => ∫ x, cost hp hu lam u v (trunc f k) x ∂bernoulliConv lam p)
      atTop (𝓝 (∫ x, f x * cost hp hu lam u v f x ∂μ)) := by
    let G := fun x => (∑ i : Word m, branch hp hu lam f i x) + (1 + f x) / lam^m
    have hg : Integrable G μ := hsum.restrict.add
      (((integrable_const (1:ℝ)).add hi.restrict).div_const _)
    have ht := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => f x * cost hp hu lam u v (trunc f k) x)
      (f := fun x => f x * cost hp hu lam u v f x) G
      (fun k => (hf.mul (trunc_cost hp hu hl hf hn k u v).1).aestronglyMeasurable)
      hg (fun k => Eventually.of_forall (weighted_bound hp hu hl hn k u v))
      (Eventually.of_forall (weighted_limit (f := f) hp hu lam u v))
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    exact (setIntegral_toReal_rnDeriv_mul hac hS).trans
      (setIntegral_eq_integral_of_ae_compl_eq_zero
        (hs.mono fun x hx hn' => (hn' hx).elim))
  have ht : (m:ℝ) * log lam⁻¹ + 1 - m * rate hp hu lam ≤
      ∫ x, f x * cost hp hu lam u v f x ∂μ := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    linarith only [rate_test hp hu hl hl' hm u v he (trunc f k) (trunc_pos hn k)
      (trunc_log hf hn k) (trunc_cost hp hu hl hf hn k u v)]
  have hle := ht.trans ((integral_mono hv.restrict hrest.restrict
    (fun x => (bound hp hu hl hn u v x).2)).trans
      (setIntegral_le_integral hrest (Eventually.of_forall hrest')))
  unfold remainder at hle
  rw [integral_sub hsum hm',integral_finsetSum _ (fun i _ => hb i)] at hle
  simp only [branch_mass hp hu hl h1, Tensor.Law.mass_one] at hle
  linarith

theorem strict_of_persistent (hl : 1/2 < lam) (hl' : lam < 1)
    (hac : bernoulliConv lam p ≪ volume) (h : Persistent lam) :
    log lam⁻¹ < rate hp hu lam := by
  obtain ⟨m,hm,u,v,hd,he⟩ := h
  let μ := bernoulliConv lam p
  let f := fun x => (μ.rnDeriv volume x).toReal
  have h0 : 0 < lam := by linarith
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hpos : ∀ᵐ x ∂μ, 0 < f x := by
    filter_upwards [Measure.rnDeriv_pos hac,hac.ae_le (Measure.rnDeriv_lt_top μ volume)]
      with x hx hx'
    exact ENNReal.toReal_pos hx.ne' hx'.ne
  have hfull := full_interval hp hu hl hl' hac
    (show MeasurableSet {x | 0 < f x} from measurableSet_lt measurable_const hf) hpos
  have hmass := common_mass hp hu h0 (f := f) (fun _ => ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv hfull u v hd
  have hh := hmass.trans_le (rate_surplus hp hu h0 hl' hac hm u v he)
  exact sub_pos.mp (pos_of_mul_pos_right hh (Nat.cast_nonneg m))

/-- Binary criterion, including the exact-overlap boundary. -/
theorem binary_iff {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hi : ¬ IsPisot a) (hs : ¬ IsSalem a) :
    bernoulliConv a⁻¹ p ≪ volume ↔ log a < rate hp hu a⁻¹ := by
  have hl : 1/2 < a⁻¹ := by
    rw [one_div,inv_lt_inv₀ (by norm_num) (by linarith : 0 < a)]
    exact ha'
  refine ⟨fun hac => ?_,algebraic_ac ha ha' halg hi hs hp hu⟩
  simpa only [inv_inv] using strict_of_persistent hp hu hl (inv_lt_one_of_one_lt₀ ha)
    hac (persistent ha ha' hi hs)

end
end Astra.Overlap
#print axioms Astra.Overlap.rate_surplus
#print axioms Astra.Overlap.strict_of_persistent
#print axioms Astra.Overlap.binary_iff
