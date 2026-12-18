import Renyi.DiscreteBounds

/-! # Finite block estimates at every order, including both endpoints -/
open Real Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace Astra.Low
open Orders (Grouping grouping)
open Many (Alphabet)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l : ℝ} {m : ℕ} (C : Grouping A l m)

lemma grouped_discrete (r : ℝ≥0∞) (n : ℕ) :
    discrete A l r (m*n) = discrete C.A (l^m) r n := by
  have he (q : ℝ) : Renyi.H A l q (m*n) = Renyi.H C.A (l^m) q n := by
    rw [Renyi.H,Renyi.H,grouped_all C]
  by_cases ht : r = ⊤
  · simp only [discrete,ht,↓reduceIte]
    exact tendsto_nhds_unique ((H_limit_top A l (m*n)).congr he) (H_limit_top C.A (l^m) n)
  simp only [discrete,ite_eq_right ht,grouped_entropy C,he]

lemma grouped_rates (hm : 0 < m) (r : ℝ≥0∞) :
    rates C.A (l^m) r = m * rates A l r := by
  have ht : Tendsto (fun n : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) tendsto_id
  have hh := ((discrete_limit A l r).comp ht).const_mul (m:ℝ)
  refine tendsto_nhds_unique (discrete_limit C.A (l^m) r) (hh.congr fun n => ?_)
  simp only [Function.comp_apply,grouped_discrete C,Nat.cast_mul]
  field_simp

variable (A)

theorem pair_bound (hl : l ≠ 0) (hu : |l| < 1) :
    ∃ (E : ℝ) (s : ℕ), 0 ≤ E ∧ ∀ r : ℝ≥0∞, ∀ n : ℕ, 0 < n →
      discrete A l r (2*n) ≤ (2*n:ℕ) * rates A l r + (E+s*log n) := by
  obtain ⟨B⟩ := grouping A l (show 0 < 2 by decide)
  have hp := sq_pos_of_ne_zero hl
  have hu' : l^2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  obtain ⟨K,s,hK,hb⟩ := Renyi.all_lists B.A hp hu'
  refine ⟨max 0 (log K),s,le_max_left _ _,fun r n hn => ?_⟩
  have h' := discrete_upper B.A hp r hn (by positivity) (hb n hn)
  rw [log_mul hK.ne' (by positivity),log_rpow (by positivity),grouped_rates B (by decide),
    Nat.cast_ofNat,← grouped_discrete B] at h'
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h',le_max_right (0:ℝ) (log K)]

theorem all_discrete (hl : l ≠ 0) (hu : |l| < 1) :
    ∃ (E : ℝ) (s : ℕ), 0 ≤ E ∧ ∀ n : ℕ, 0 < n → ∀ r : ℝ≥0∞,
      discrete A l r n ≤ n * rates A l r + (E+s*log n) := by
  obtain ⟨E,s,hE,h⟩ := pair_bound A hl hu
  let B := log (Renyi.atoms A l 1).card
  have hb : 0 ≤ B := (discrete_range A l 1 1).1.trans (discrete_range A l 1 1).2
  refine ⟨E+B,s,add_nonneg hE hb,fun n hn r => ?_⟩
  have h1 : discrete A l r 1 ≤ B := (discrete_range A l r 1).2
  have h0 := rates_nn A l r
  by_cases he : n = 1
  · subst n
    rw [Nat.cast_one,log_one,mul_zero]
    linarith
  let k := n/2
  have hk : 0 < k := by unfold k; omega
  have hm := mul_le_mul_of_nonneg_left
    (log_le_log (show (0:ℝ) < k by positivity) (show (k:ℝ) ≤ n by
      exact_mod_cast (show k ≤ n by unfold k; omega))) (Nat.cast_nonneg s)
  have hh := h r k hk
  have hx := mul_le_mul_of_nonneg_right
    (show ((2*k:ℕ):ℝ) ≤ n by exact_mod_cast (show 2*k ≤ n by unfold k; omega)) h0
  rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with hn'|hn'
  · have ha : discrete A l r n = discrete A l r (2*k) :=
      congrArg (discrete A l r) hn'
    linarith only [ha,hh,hx,hm,hb]
  have ha : discrete A l r n ≤ discrete A l r (2*k) + discrete A l r 1 :=
    (congrArg (discrete A l r) hn').le.trans (discrete_subadd A l r _ _)
  linarith only [ha,h1,hh,hx,hm]

end
end Astra.Low
#print axioms Astra.Low.all_discrete
