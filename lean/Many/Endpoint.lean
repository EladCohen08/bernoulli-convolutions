import Many.Truncate
import Overlap.Full

open MeasureTheory Filter Topology Real Finset
open scoped Classical ENNReal
namespace Astra.Many
open Information
open Overlap (observed excluded_budget volume_affine)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ}

variable {m : ℕ} {f : ℝ → ℝ}
def Persistent (lam : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ u v : Fin m → α,
    |val A m lam u - val A m lam v| < lam^m * (1/(1-lam)) ∧
    ∀ n (x y : Fin n → α),
      val A m lam u + lam^m * val A n lam x ≠ val A m lam v + lam^m * val A n lam y

def remainder (lam : ℝ) (f : ℝ → ℝ) (u v : Word α m) (x : ℝ) :=
  (∑ i : Word α m, branch A lam f i x) -
    min (branch A lam f u x) (branch A lam f v x)

private lemma bound (hl : 0 < lam) (hn : ∀ x, 0 ≤ f x) (u v : Word α m) (x : ℝ) :
    0 ≤ f x * cost A lam u v f x ∧
    f x * cost A lam u v f x ≤ remainder A lam f u v x := by
  refine ⟨mul_nonneg (hn x) (cost_bounds A hl hn u v x).1,?_⟩
  by_cases h : f x = 0
  · rw [h,zero_mul]
    exact sub_nonneg.mpr ((min_le_left ..).trans
      (single_le_sum (fun i _ => branch_nonneg A hl hn i x) (mem_univ _)))
  have he (i : Word α m) : f x * test A lam m f x i = branch A lam f i x := by
    unfold test branch
    field_simp
  unfold cost remainder
  rw [mul_sub,mul_sum,mul_min_of_nonneg _ _ (hn x)]
  simp only [he,le_refl]


variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem rate_surplus (hl : 0 < lam) (hl' : lam < 1) (hac : law A lam ≪ volume)
    (hm : 0 < m) (u v : Word α m) (he : ∀ n (x y : Word α n),
      val A m lam u + lam^m * val A n lam x ≠ val A m lam v + lam^m * val A n lam y) :
    let f := fun x => ((law A lam).rnDeriv volume x).toReal
    (∫ x, min (branch A lam f u x) (branch A lam f v x)) ≤
      m * (rate A lam - log lam⁻¹) := by
  intro f
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hn (x) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hi : Integrable f := Measure.integrable_toReal_rnDeriv
  have h1 : ∫ x, f x = 1 := (Measure.integral_toReal_rnDeriv hac).trans probReal_univ
  let S := Set.Icc (-(1/(1-lam))) (1/(1-lam))
  have hS : MeasurableSet S := measurableSet_Icc
  have hs : ∀ᵐ x ∂law A lam, x ∈ S := by
    filter_upwards [support_bound A hl hl'] with x hx
    exact abs_le.mp hx
  let μ := (volume : Measure ℝ).restrict S
  let : IsFiniteMeasure μ := by unfold μ S; infer_instance
  have hb := branch_int (m := m) A hl hi
  have hsum : Integrable (fun x => ∑ i : Word α m, branch A lam f i x) :=
    integrable_finsetSum _ (fun i _ => hb i)
  have hm' : Integrable (fun x => min (branch A lam f u x) (branch A lam f v x)) :=
    (hb u).inf (hb v)
  have hrest : Integrable (remainder A lam f u v) := hsum.sub hm'
  have hrest' (x) : 0 ≤ remainder A lam f u v x :=
    (bound A hl hn u v x).1.trans (bound A hl hn u v x).2
  have hv : Integrable (fun x => f x * cost A lam u v f x) := by
    refine hrest.mono' (by unfold cost test; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (bound A hl hn u v x).1]
    exact (bound A hl hn u v x).2
  have hlim : Tendsto
      (fun k => ∫ x, cost A lam u v (trunc f k) x ∂law A lam)
      atTop (𝓝 (∫ x, f x * cost A lam u v f x ∂μ)) := by
    let G := fun x => (∑ i : Word α m, branch A lam f i x) + (1 + f x) / lam^m
    have hg : Integrable G μ := hsum.restrict.add
      (((integrable_const (1:ℝ)).add hi.restrict).div_const _)
    have ht := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => f x * cost A lam u v (trunc f k) x)
      (f := fun x => f x * cost A lam u v f x) G
      (fun k => (hf.mul (trunc_cost A hl hf hn k u v).1).aestronglyMeasurable)
      hg (fun k => Eventually.of_forall (weighted_bound A hl hn k u v))
      (Eventually.of_forall (weighted_limit (f := f) A lam u v))
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    exact (setIntegral_toReal_rnDeriv_mul hac hS).trans
      (setIntegral_eq_integral_of_ae_compl_eq_zero
        (hs.mono fun x hx hn' => (hn' hx).elim))
  have ht : (m:ℝ) * log lam⁻¹ + 1 - m * rate A lam ≤
      ∫ x, f x * cost A lam u v f x ∂μ := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    linarith only [rate_test A hl hl' hm u v he (trunc f k) (trunc_pos hn k)
      (trunc_log hf hn k) (trunc_cost A hl hf hn k u v)]
  have hle := ht.trans ((integral_mono hv.restrict hrest.restrict
    (fun x => (bound A hl hn u v x).2)).trans
      (setIntegral_le_integral hrest (Eventually.of_forall hrest')))
  unfold remainder at hle
  rw [integral_sub hsum hm',integral_finsetSum _ (fun i _ => hb i)] at hle
  simp only [branch_mass A hl h1, Tensor.Law.mass_one] at hle
  linarith

theorem strict_of_persistent (hl : 1/2 < lam) (hl' : lam < 1)
    (hac : law A lam ≪ volume) (h : Persistent A lam) :
    log lam⁻¹ < rate A lam := by
  obtain ⟨m,hm,u,v,hd,he⟩ := h
  let μ := law A lam
  let f := fun x => (μ.rnDeriv volume x).toReal
  have h0 : 0 < lam := by linarith
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hpos : ∀ᵐ x ∂μ, 0 < f x := by
    filter_upwards [Measure.rnDeriv_pos hac,hac.ae_le (Measure.rnDeriv_lt_top μ volume)]
      with x hx hx'
    exact ENNReal.toReal_pos hx.ne' hx'.ne
  have hfull := full_interval A hl hl' hac
    (show MeasurableSet {x | 0 < f x} from measurableSet_lt measurable_const hf) hpos
  have hmass := common_mass A h0 (f := f) (fun _ => ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv hfull u v hd
  have hh := hmass.trans_le (rate_surplus A h0 hl' hac hm u v he)
  exact sub_pos.mp (pos_of_mul_pos_right hh (Nat.cast_nonneg m))

end
end Astra.Many
#print axioms Astra.Many.strict_of_persistent
