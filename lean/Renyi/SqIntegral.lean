import Renyi.SqCover

/-! # Every real logarithmic moment of the Fourier energy -/
open MeasureTheory Real Finset Filter Metric
open scoped Classical
namespace Astra.Square
open Many (Alphabet law)
noncomputable section

variable {β a L : ℝ} {k : ℝ → ℝ} {f : ℝ → ℝ} {n m : ℕ}

def logWeight (s x : ℝ) := (1 + log (2+|x|))^s

lemma logWeight_one (x : ℝ) : 1 ≤ 1 + log (2+|x|) :=
  le_add_of_nonneg_right (log_nonneg (by linarith [abs_nonneg x]))

lemma continuous_logWeight (s : ℝ) : Continuous (logWeight s) := by
  apply Continuous.rpow_const (by fun_prop (disch := intros; positivity))
  intro x
  exact Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (logWeight_one x)))

lemma weighted_layer (hb : 1 < β) (ha : 0 < a) (ha' : a ≤ 1)
    (hl : Gentle β k L) (hL : 0 ≤ L) (hf : ∀ n x, ‖f x‖ ≤ score β k n (x/a))
    {s : ℝ} (hm : s ≤ m) (hn : 0 < n) :
    (∫ x in tiles a (band β n), ‖logWeight s x * f x‖) ≤
    2*a * ((4+log β)^m * (n:ℝ)^m * exp (L*1) * energy β k n) := by
  have hp := log_pos hb
  rw [energy,mul_sum]
  apply tiles_bound (f := fun x => logWeight s x * f x) ha
  · exact fun j _ => by have := score_pos β k n j; positivity
  intro j hj x hx
  have hw := logWeight_one x
  have hw0 : 0 < 1 + log (2+|x|) := zero_lt_one.trans_le hw
  have hx' : |x/a-j| ≤ 1 := by
    rw [← div_mul_cancel₀ x ha.ne'] at hx
    rw [mem_closedBall,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos ha] at hx
    exact (mul_le_iff_le_one_left ha).mp hx
  have hw' : logWeight s x ≤ (4+log β)^m * (n:ℝ)^m := by
    rw [← mul_pow]
    exact (rpow_le_rpow_of_exponent_le hw hm).trans (by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hw0.le (log_estimate hb ha ha' hn hj hx) _)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ logWeight s x from rpow_nonneg hw0.le s),mul_assoc _ (exp _)]
  exact mul_le_mul hw' ((hf n x).trans (score_compare hl n hL hx')) (norm_nonneg _) (by positivity)

theorem log_integrable (hb : 1 < β) (ha : 0 < a) (ha' : a ≤ 1)
    (hl : Gentle β k L) (hL : 0 ≤ L) (he : SummableShells β k)
    (hc : Continuous f) (hf : ∀ n x, ‖f x‖ ≤ score β k n (x/a)) (s : ℝ) :
    Integrable (fun x => logWeight s x * f x) volume := by
  obtain ⟨m,hm⟩ := exists_nat_gt s
  obtain ⟨K,hK,_,he'⟩ := he
  rw [← integrableOn_univ,← covers hb ha]
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun i => ((continuous_logWeight s).mul hc).continuousOn.integrableOn_compact
      (compact_tiles a (layer β i))) ?_
  have hsum := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left
    (2*a * ((4+log β)^m * exp (L*1) * K))
  apply hsum.of_norm_bounded_eventually_nat
  filter_upwards [he' (m+2),eventually_gt_atTop 0] with n he0 hn
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    layer,ite_eq_right hn.ne']
  refine (weighted_layer hb ha ha' hl hL hf hm.le hn).trans ?_
  have hp := log_pos hb
  have ht := mul_le_mul_of_nonneg_left he0
    (show 0 ≤ (4+log β)^m * (n:ℝ)^m * exp (L*1) by positivity)
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*a)).trans_eq
  rw [pow_add]
  field_simp

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {Q : ℕ} {v : ℝ}

lemma char_score (hb : 1 < β) (hq : Period β Q) (hv : 0 < v) (hv' : v < 1) (n : ℕ) (x : ℝ) :
    ‖‖charFun (law A β⁻¹) x‖^2‖ ≤ score β (penalty A Q v) n (x/angle Q) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h0 : 0 < β := by linarith
  have he := Many.norm_charFun_le_prod A (by positivity) (inv_lt_one_of_one_lt₀ hb) x (range n)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [← prod_pow]
  refine le_trans (le_of_eq ?_) (pure_product_bound A Q hv hv' β n _)
  apply prod_congr rfl
  intro i _
  unfold pure
  rw [mul_assoc,div_mul_cancel₀ _ (angle_pos hq.pos).ne',mul_comm]

def LogEnergy (μ : Measure ℝ) :=
  ∀ s : ℝ, Integrable (fun t => (1+log (2+|t|))^s * ‖charFun μ t‖^2) volume

theorem log_energy_of_fine (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hf : FinePairs A β) :
    LogEnergy (law A β⁻¹) := by
  obtain ⟨_,hβ⟩ := base_exists hb ha hp hs
  obtain ⟨_,hq⟩ := period_exists hb
  obtain ⟨v,hv,hv',he⟩ := energy_of_fine A hβ hq hf
  have h := penalty_regular A hb hq hv hv'
  exact log_integrable hb (angle_pos hq.pos) (hq.small.trans (by linarith [inv_pos.mpr hβ.α_pos]))
    h.gentle h.pos he (continuous_charFun.norm.pow 2) (char_score A hb hq hv hv')

theorem log_energy (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hd : OftenSeparated A β⁻¹)
    (hg : log β < Renyi.h A β⁻¹ 2) : LogEnergy (law A β⁻¹) :=
  log_energy_of_fine A hb ha hp hs (fine_of_gap A hd hg)

end
end Astra.Square
#print axioms Astra.Square.log_energy
