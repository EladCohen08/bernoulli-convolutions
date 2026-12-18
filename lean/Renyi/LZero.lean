import Renyi.LBalls

/-! # The support endpoint by comparison with small positive orders -/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) {β q : ℝ}

lemma weight_le_cell {Ω I : Type} [Fintype Ω] (P : Law Ω) (c : Ω → I) (x : Ω) :
    P.w x ≤ P.cell c x := by
  rw [Law.cell_eq]
  have h := single_le_sum
    (f := fun y => P.w y * flag (c y = c x))
    (fun _ _ => mul_nonneg (P.pos _) (flag_nonneg _)) (mem_univ x)
  rw [flag_true (rfl : c x = c x),mul_one] at h
  exact h

lemma order_loss (hq : 0 ≤ q) (n : ℕ) :
    log (coarse A β 0 n) - q * (Free.logBudget A * n) ≤ log (coarse A β q n) := by
  let B := Free.logBudget A * n
  have he : exp (-(q*B)) * coarse A β 0 n ≤ coarse A β q n := by
    rw [coarse,coarse,en_full (Free.full_word A n),en_full (Free.full_word A n),← Law.mul]
    apply Law.mono
    intro x
    have hp := Law.cell_pos _ (Free.full_word A n) (bin A β n) x
    have hh := log_le_log (Free.full_word A n x) (weight_le_cell _ (bin A β n) x)
    have hs : -B ≤ log ((wordLaw A n).cell (bin A β n) x) := by
      unfold B
      linarith only [Free.word_surprise A x,hh]
    rw [rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hs hq])
  have hp := coarse_pos A β 0 n
  have hh := log_le_log (mul_pos (exp_pos _) hp) he
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp,add_comm,← sub_eq_add_neg] at hh
  exact hh

lemma pressure_loss (hb : 1 < β) (hq : 0 ≤ q) (hu : q ≤ 1) :
    pressure A β 0 - q * Free.logBudget A ≤ pressure A β q := by
  apply le_of_tendsto_of_tendsto'
    ((exact_rate A hb le_rfl zero_le_one).sub_const (q * Free.logBudget A))
    (exact_rate A hb hq hu)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [Nat.cast_zero,div_zero,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hq (Free.logBudget_nn A))
  have h := div_le_div_of_nonneg_right (order_loss A (β := β) hq n)
    (by positivity : 0 ≤ (n:ℝ))
  rwa [sub_div,← mul_assoc,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)] at h

lemma pressure_zero (hb : 1 < β) :
    pressure A β 0 = min (log β) (exactPressure A β⁻¹ 0) := by
  have : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  apply le_antisymm
  · exact le_min
      (by simpa [line] using pressure_le_line A hb le_rfl (t := 0) ⟨le_rfl,zero_le_one⟩)
      (by simpa [line] using pressure_le_line A hb le_rfl (t := 1) ⟨zero_le_one,le_rfl⟩)
  refine le_ciInf fun t => ?_
  rw [line,zero_div]
  generalize exactPressure A β⁻¹ 0 = a
  linarith only [mul_le_mul_of_nonneg_left (min_le_left (log β) a)
    (sub_nonneg.mpr t.property.2),mul_le_mul_of_nonneg_left
      (min_le_right (log β) a) t.property.1]

lemma approximate_zero (hb : 1 < β) {b : ℝ} (hh : b < pressure A β 0) :
    ∃ q, 0 < q ∧ q ≤ 1 ∧ b < pressure A β q := by
  have ht : Tendsto (fun q : ℝ => pressure A β 0 - q*Free.logBudget A) (𝓝[>] 0)
      (𝓝 (pressure A β 0)) := by
    simpa using (tendsto_const_nhds (x := pressure A β 0)).sub
      (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0)).mono_right nhdsWithin_le_nhds).mul_const (Free.logBudget A))
  have hp : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  obtain ⟨q,hq,hu,he⟩ := (hp.and
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
     (ht.eventually (eventually_gt_nhds hh)))).exists
  exact ⟨q,hq,hu.le,he.trans_le (pressure_loss A hb (le_of_lt hq) hu.le)⟩

end
end Astra.Low
