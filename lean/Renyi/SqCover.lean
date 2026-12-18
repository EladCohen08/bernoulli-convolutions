import Renyi.SqMain

/-! # Integrating upper bounds sampled on geometric shells -/
open Real Finset Filter MeasureTheory Metric
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β a L : ℝ} {k : ℝ → ℝ} {n : ℕ} {f : ℝ → ℝ}

def layer (β : ℝ) (n : ℕ) := if n = 0 then frame 1 else band β n
def tiles (a : ℝ) (s : Finset ℤ) := ⋃ j ∈ s, closedBall (j*a) a

lemma compact_tiles (a : ℝ) (s : Finset ℤ) : IsCompact (tiles a s) :=
  s.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)

lemma covers (hb : 1 < β) (ha : 0 < a) :
    (⋃ n : ℕ, tiles a (layer β n)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let j := round (x/a)
  have h : ∃ n : ℕ, |(j:ℝ)| ≤ β^n :=
    ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop _)).exists
  refine Set.mem_iUnion.mpr ⟨Nat.find h,Set.mem_iUnion₂.mpr ⟨j,?_,?_⟩⟩
  · have hh := Nat.find_spec h
    by_cases hn : Nat.find h = 0
    · simp only [hn,pow_zero] at hh
      simpa only [layer,ite_eq_left hn] using frame_mem.mpr hh
    rw [layer,ite_eq_right hn,band,mem_filter]
    refine ⟨frame_mem.mpr hh,?_⟩
    have he := lt_of_not_ge (Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos))
    have hx : β^(Nat.find h) = β * β^(Nat.find h-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    rw [hx]
    exact mul_lt_mul_of_pos_left he (by linarith)
  · rw [mem_closedBall,Real.dist_eq,← div_le_one ha,← abs_of_pos ha,← abs_div]
    rw [abs_of_pos ha,sub_div,mul_div_cancel_right₀ _ ha.ne']
    exact (abs_sub_round _).trans (by norm_num)

lemma tiles_bound (ha : 0 < a)
    (s : Finset ℤ) (b : ℤ → ℝ) (hb : ∀ j ∈ s, 0 ≤ b j)
    (h : ∀ j ∈ s, ∀ x ∈ closedBall (j*a) a, ‖f x‖ ≤ b j) :
    (∫ x in tiles a s, ‖f x‖) ≤ 2*a * ∑ j ∈ s, b j := by
  let g (j : ℤ) := (closedBall (j*a) a).indicator (fun _ => b j)
  have hi (j : ℤ) (_ : j ∈ s) : Integrable (g j) volume :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hs := (compact_tiles a s).measurableSet
  rw [← integral_indicator hs]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) (integrable_finsetSum s hi) ?_).trans_eq ?_
  · filter_upwards with x
    have hn (j) (hj : j ∈ s) : 0 ≤ g j x :=
      Set.indicator_nonneg (fun _ _ => hb j hj) _
    by_cases hx : x ∈ tiles a s
    · rw [Set.indicator_of_mem hx]
      obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
      apply le_trans _ (single_le_sum hn hj)
      unfold g
      rw [Set.indicator_of_mem hxj]
      exact h j hj x hxj
    rw [Set.indicator_of_notMem hx]
    exact sum_nonneg hn
  · rw [integral_finsetSum _ hi,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold g
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
      Real.volume_real_closedBall ha.le]

lemma log_estimate (hb : 1 < β) (ha : 0 < a) (ha' : a ≤ 1)
    (hn : 0 < n) {j : ℤ} (hj : j ∈ band β n) {x : ℝ} (hx : x ∈ closedBall (j*a) a) :
    1 + log (2+|x|) ≤ (4 + log β)*n := by
  have h0 : 0 < β := by linarith
  have ht : |x-j*a| ≤ a := by rw [← Real.dist_eq]; exact mem_closedBall.mp hx
  have hh := frame_mem.mp (mem_filter.mp hj).1
  have hh' : |x| ≤ 1 + β^n := by
    calc
      _ = |x-j*a+j*a| := by ring_nf
      _ ≤ |x-j*a| + |j*a| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_pos ha]
        exact add_le_add (ht.trans ha') ((mul_le_of_le_one_right (abs_nonneg _) ha').trans hh)
  have h : log (2+|x|) ≤ log (4*β^n) :=
    log_le_log (by positivity) (by linarith [one_le_pow₀ hb.le (n := n)])
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn,Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<4)]

end
end Astra.Square
