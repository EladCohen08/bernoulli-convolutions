import Renyi.SqDigit
import Renyi.SqIID
import Renyi.SqArithmetic

/-! # Analytic and arithmetic inputs for the sampled logarithmic energy -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
open Many (Alphabet)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {β u v : ℝ} {Q : ℕ}

lemma angle_gap (hq : 0 < Q) (t : ℝ) : gap t ≤ Q * gap (t/Q) := by
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  refine (gap_le t ((Q:ℤ)*round (t/Q))).trans_eq ?_
  rw [Int.cast_mul,Int.cast_natCast,gap]
  nth_rw 3 [← abs_of_pos hq']
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hq'.ne']

lemma penalty_controls (hq : 0 < Q) (hu : 0 < u) (hu1 : u < 1) :
    ∃ C, Controls (penalty A Q u) C := by
  let d := 8 * A.p A.left * A.p A.right
  have hd : 0 < d := by unfold d; have := A.pos A.left; have := A.pos A.right; positivity
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  refine ⟨(Q:ℝ)^2/(u*d),by positivity,penalty_nn A Q hu hu1,fun t => ?_⟩
  have hp : pure A Q t ≤ 1 - d * gap (t/Q)^2 := by
    unfold pure angle
    rw [show t*(2*π/Q) = 2*π*(t/Q) by ring]
    exact Many.factor_gap A _ _ (gap_nonneg _) le_rfl
  have h1 := minus_log_ge (mixed_pos A Q hu hu1 t)
  have h2 : u*d*gap (t/Q)^2 ≤ penalty A Q u t := by
    unfold mixed at h1
    unfold penalty mixed
    linarith only [h1,mul_le_mul_of_nonneg_left hp hu.le]
  refine (pow_le_pow_left₀ (gap_nonneg _) (angle_gap hq t) 2).trans ?_
  rw [mul_pow,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr
    (by linarith only [h2])) (sq_nonneg _)

lemma penalty_add (Q : ℕ) (hu : 0 < u) (hu1 : u < 1) :
    AddCost (penalty A Q u) (3/(1-u)^2) := by
  have h := trig_cost (thin A hu hu1.le) (phase A Q) (sub_pos.mpr hu1)
    (fun t => by rw [thin_trig]; exact mixed_floor _ _ hu _)
  simp_rw [thin_trig] at h
  exact h

lemma phase_series (hb : 1 < β) (hq : Period β Q) (n : ℕ) (x : Fin n → α × α) :
    |series β (phase A Q) n x| + β⁻¹^n * (1/8) ≤ 1/8 :=
  series_range hb (fun i => (phase_le A hq.pos i).trans hq.small) n x

lemma score_prod (Q : ℕ) (hu : 0 < u) (hu1 : u < 1) (β : ℝ) (n : ℕ) (t : ℝ) :
    score β (penalty A Q u) n t =
      ∏ i ∈ range n, mixed A Q u (β⁻¹^i*t) := by
  simp only [score,charge,penalty,sum_neg_distrib,neg_neg,Real.exp_sum]
  exact prod_congr rfl fun _ _ => exp_log (mixed_pos A Q hu hu1 _)

lemma penalty_realized (hb : 1 < β) (hq : Period β Q) (hu : 0 < u) (hu1 : u < 1)
    (n : ℕ) : Realizes β (penalty A Q u) n ((thin A hu hu1.le).iid (Fin n))
      (series β (phase A Q) n) := by
  have h0 : 0 < β := by linarith
  have hs := thin_sym A Q hu hu1.le
  refine ⟨fun x => (le_add_of_nonneg_right (by positivity : 0 ≤ β⁻¹^n*(1/8))).trans
    (phase_series A hb hq n x),fun t => ?_,series_sin hs β n⟩
  exact (series_cos hs β n t).trans (by simp only [thin_trig,score_prod A Q hu hu1])

lemma penalty_reps (hb : 1 < β) (hq : Period β Q) (hu : 0 < u) (hu1 : u < 1) :
    Represents β (penalty A Q u) :=
  fun n => ⟨_,_,_,_,penalty_realized A hb hq hu hu1 n⟩

lemma penalty_regular (hb : 1 < β) (hq : Period β Q) (hu : 0 < u) (hu1 : u < 1) :
    Regular β (penalty A Q u) (2*windowC) ((1-u)⁻¹/(1-β⁻¹)) := by
  have hδ := sub_pos.mpr hu1
  have h0 : 0 < β := by linarith
  have h1 := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  refine ⟨hb,penalty_nn A Q hu hu1,penalty_zero A Q u,
    (penalty_reps A hb hq hu hu1).wide hb,by linarith [windowC_one],
    gentle_of_lip hb (by positivity) ?_,by positivity⟩
  have hx (i) : |phase A Q i| ≤ 1 := (phase_le A hq.pos i).trans
    (hq.small.trans (by linarith [inv_pos.mpr h0]))
  intro x y
  have h := smooth_cost (thin A hu hu1.le) (phase A Q) hx hδ
    (fun t => by rw [thin_trig]; exact mixed_floor _ _ hu _) x y
  simp only [thin_trig] at h
  exact h

lemma penalty_tidy (hb : 1 < β) (hq : Period β Q) (hu : 0 < u) (hu1 : u < 1) :
    ∃ B, Tidy β (penalty A Q u) B := by
  have h := penalty_regular A hb hq hu hu1
  exact ⟨_,tidy_of_gentle h.pos h.gentle h.zero h.nonneg (fun t =>
    neg_le_neg (log_le_log (sub_pos.mpr hu1) (mixed_floor A Q hu t)))⟩

lemma penalty_slack (Q : ℕ) (hu : 0 < u) (huv : u < v) (hv : v < 1) (t : ℝ) :
    penalty A Q u t ≤ (1-(v-u)*(1-v)) * penalty A Q v t :=
  slack hu huv hv (pure_nonneg ..) (pure_le ..)

end
end Astra.Square
