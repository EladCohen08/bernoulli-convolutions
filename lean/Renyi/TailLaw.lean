import Renyi.Stopping
import Renyi.Cover

/-! # A multiplicative bound for the distribution of density values -/
open MeasureTheory Real Metric Filter Topology
open scoped ENNReal Classical
namespace Astra.Renyi
open Many
noncomputable section

structure TailLaw (μ : Measure ℝ) (C D : ℝ) : Prop where
  one_lt : 1 < C
  one_le : 1 ≤ D
  bound : ∀ v t : ℝ, 1 ≤ v → 1 ≤ t → F μ (C*v*t) ≤ D * F μ v * F μ t

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l : ℝ}

theorem tail_law_at (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume)
    {k : ℕ} (hk : l^k < 1/6) :
    TailLaw (law A l) (2*(4/l^k)*(1/(1-l))) (4/l^k) := by
  let D := 4/l^k
  let B := 1/(1-l)
  have hd : 1 ≤ D := (le_div_iff₀ (pow_pos hl k)).mpr (by linarith)
  have hb : 1 ≤ B := (le_div_iff₀ (by linarith : 0 < 1-l)).mpr (by linarith)
  have hc : 2 ≤ 2*D*B := by nlinarith [one_le_mul_of_one_le_of_one_le hd hb]
  refine ⟨by change 1 < 2*D*B; linarith,hd,fun v t hv ht => ?_⟩
  have hD : 0 < D := by linarith
  refine compare_cover (high_meas _ t) (mul_nonneg hD.le (F_nn _ v))
    (radius l) (radius_pos hl hu) B (fun n => ?_) ?_
  · exact mul_le_of_le_one_left (by linarith : 0 ≤ B) (pow_le_one₀ hl.le hu.le)
  filter_upwards [stopping hl hu ha hk ht] with x hx
  intro he
  have ht' : 0 < t := by linarith
  have hd' : 2*t < density (law A l) x :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (hc.trans (le_mul_of_one_le_right (by linarith) hv)) ht'.le) he
  obtain ⟨m,hm,hm'⟩ := hx hd'
  exact ⟨m,local_high A hl hu ha m x ht' (lt_of_lt_of_le zero_lt_one hv) hD hm hm'⟩

/-- Constants independent of the probabilities and the normalized alphabet. -/
theorem tail_law (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume) :
    ∃ C D : ℝ, TailLaw (law A l) C D := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/6) hu
  exact ⟨_,_,tail_law_at A hl hu ha hk⟩

end
end Astra.Renyi
#print axioms Astra.Renyi.tail_law
