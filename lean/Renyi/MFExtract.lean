import Renyi.MFFinitePack

/-! # Extract separated words under any positive alphabet law -/
open Finset Real
open scoped Classical
namespace Astra.Multifractal
open Square Orders
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val)
open Renyi (radius radius_pos)
variable {l D δ d v : ℝ}

lemma window_exponent (hl : 0 < l) (hu : l < 1) (hD : 0 < D)
    (hd : v < d * log l⁻¹) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, exp (v*n) * window l D n ^ d ≤ δ := by
  let C := (D+2)/(1-l)
  have hC : 0 < C := div_pos (by linarith) (by linarith)
  have he (n : ℕ) : window l D n = C * l^n := by
    unfold window radius C
    ring
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [ht.eventually (eventually_ge_atTop (d * log C - log δ))] with n hn
  rw [he,← log_le_log_iff (mul_pos (exp_pos _) (rpow_pos_of_pos (mul_pos hC (pow_pos hl _)) _)) hδ,
    log_mul (exp_pos _).ne' (rpow_pos_of_pos (mul_pos hC (pow_pos hl _)) _).ne',
    log_exp,log_rpow (mul_pos hC (pow_pos hl _)),log_mul hC.ne' (pow_pos hl _).ne',log_pow]
  rw [log_inv] at hn
  linarith

variable {α : Type} [Fintype α] (A : Alphabet α) (f : α → ℝ) {u : ℝ}

def total {n : ℕ} (x : Word α n) : ℝ := ∑ i, f (x i)

lemma mean_total (n : ℕ) : (wordLaw A n).E (total f) = (single A).E f * n := by
  unfold total wordLaw
  rw [Law.sumE _ univ (fun (i : Fin n) (x : Word α n) => f (x i))]
  simp only [Law.marginal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem extract (hl : 0 < l) (hu : l < 1) (hD : 0 < D)
    (hf : ∀ x, 0 ≤ f x) (hmean : (single A).E f < u)
    (hv : v < min (log l⁻¹) (Many.rate A l)) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℝ, Separated S (D*radius l n) ∧
      exp (v*n) ≤ (S.card:ℝ) ∧
      ∀ y ∈ S, ∃ x : Word α n, val A n l x = y ∧ total f x ≤ u*n := by
  have hp := log_pos ((one_lt_inv₀ hl).mpr hu)
  obtain ⟨d,hd,hd'⟩ := exists_between
    (show v / log l⁻¹ < min 1 (Many.rate A l / log l⁻¹) from lt_min
      ((div_lt_one hp).mpr (lt_min_iff.mp hv).1) ((div_lt_div_iff_of_pos_right hp).mpr
        (lt_min_iff.mp hv).2))
  let δ := (1 - (single A).E f / u) / 2
  have hu' := ((single A).nonneg hf).trans_lt hmean
  have hδ : 0 < δ := half_pos (sub_pos.mpr ((div_lt_one hu').mpr hmean))
  filter_upwards [crowd_tail_small A hl hu hD hd' hδ,window_exponent hl hu hD
    ((div_lt_iff₀ hp).mp hd) hδ,eventually_gt_atTop 0] with n hn hn' hn0
  have hm : (wordLaw A n).E (total f) / (u*n) ≤ 1-2*δ := by
    rw [mean_total,mul_div_mul_right _ _ (by positivity : (n:ℝ) ≠ 0)]
    unfold δ
    linarith
  obtain ⟨S,hs,hc,he⟩ := select_outputs (wordLaw A n) (val A n l) (total f)
    (mul_nonneg hD.le (radius_pos hl hu n).le) (by positivity : 0 < u*(n:ℝ))
    (fun _ => sum_nonneg fun _ _ => hf _) hm hn.le
  exact ⟨S,hs,le_of_mul_le_mul_right (hn'.trans hc)
    (rpow_pos_of_pos (window_pos hl hu hD n) _),he⟩

end
end Astra.Multifractal
