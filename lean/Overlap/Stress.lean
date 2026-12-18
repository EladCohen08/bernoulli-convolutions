import Overlap.Converse
import Overlap.Algebraic

/-! # Every exact collision invalidates a letter-only test
For each such contraction a whole open bias interval gives false
positives. This uses neither algebraicity nor the strict endpoint. -/
open Real Finset Filter Topology MeasureTheory
open scoped Classical
namespace Astra.Overlap
open Information Density
noncomputable section

variable {p lam : ℝ} {n : ℕ}

lemma collision_loss (hp : 0 < p) (hu : p < 1)
    {x y : Fin n → Bool} (hne : x ≠ y) (he : value n lam x = value n lam y) :
    entropy hp hu lam n < n * binEntropy p := by
  let L := coin n p hp hu
  have hfull : observed L.wt id = n * binEntropy p := by
    rw [← coin_entropy hp hu n]
    exact terminal_entropy _ (by intro i b; simp only [L,coin]; split <;> linarith) _
      Function.injective_id
  rw [← hfull]
  have hpos (u : Fin n → Bool) : 0 < L.wt u := positive hp hu n u
  have hmono (u v : Fin n → Bool) :
      (if v = u then L.wt v else 0) ≤ (if value n lam v = value n lam u then L.wt v else 0) := by
    by_cases h : v = u
    · subst v; simp
    · rw [ite_eq_right h]; split <;> simp [(hpos v).le]
  refine sum_lt_sum (fun u _ => ?_) ⟨x,mem_univ _,?_⟩
  · exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log (mass_pos hpos id u)
      (sum_le_sum fun v _ => by simpa [L] using hmono u v))) (hpos u).le
  · apply mul_lt_mul_of_pos_left _ (hpos x)
    apply neg_lt_neg
    apply log_lt_log (mass_pos hpos id x)
    exact sum_lt_sum (fun v _ => by simpa [L] using hmono x v)
      ⟨y,mem_univ _,by simp [hne.symm,he,positive hp hu n y]⟩

private def weight (n : ℕ) (p : ℝ) (x : Fin n → Bool) := ∏ i, if x i then p else 1-p

private lemma continuous_block (hp : 0 < p) (hu : p < 1) (n : ℕ) (lam : ℝ) :
    ContinuousAt (fun q => observed (weight n q) (value n lam)) p := by
  have hw (x) : ContinuousAt (fun q => weight n q x) p := by
    unfold weight
    apply tendsto_finsetProd
    intro i _
    split <;> first | exact tendsto_id | exact tendsto_const_nhds.sub tendsto_id
  unfold observed
  apply tendsto_finsetSum
  intro x _
  refine (hw x).mul (ContinuousAt.neg (ContinuousAt.log ?_ (prob_pos hp hu lam n x).ne'))
  unfold mass
  apply tendsto_finsetSum
  intro y _
  split <;> first | exact hw y | exact continuousAt_const

/-- Every collision produces an open interval of false positives for the
single-letter test, beginning at its lower critical bias. -/
theorem interval_of_collision (hl : 1/2 < lam) (hu : lam < 1)
    {x y : Fin n → Bool} (hne : x ≠ y) (he : value n lam x = value n lam y) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r ≤ 1/2 ∧ binEntropy l = log lam⁻¹ ∧
      ∀ p ∈ Set.Ioo l r, log lam⁻¹ < binEntropy p ∧
        ¬ bernoulliConv lam p ≪ volume := by
  have hl0 : 0 < lam := by linarith
  have hc : 0 < log lam⁻¹ := log_pos ((one_lt_inv₀ hl0).mpr hu)
  have hd : log lam⁻¹ < log 2 := log_lt_log (by positivity)
    (by rw [inv_lt_iff_one_lt_mul₀ hl0]; linarith)
  obtain ⟨l,hl',heq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2⁻¹)
    binEntropy_continuous.continuousOn (show log lam⁻¹ ∈ Set.Icc _ _ by rw [binEntropy_zero,binEntropy_two_inv]; exact ⟨hc.le,hd.le⟩)
  have h0 : 0 < l := hl'.1.lt_of_ne (by intro e; subst l; rw [binEntropy_zero] at heq; linarith)
  have h1 : l < 2⁻¹ := hl'.2.lt_of_ne (by intro e; subst l; rw [binEntropy_two_inv] at heq; linarith)
  have h2 : l < 1 := by linarith
  have hlt := collision_loss h0 h2 hne he
  rw [heq] at hlt
  have hor : ∀ᶠ q in 𝓝 l, observed (weight n q) (value n lam) < n * log lam⁻¹ :=
    (continuous_block h0 h2 n lam).eventually (gt_mem_nhds hlt)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hor
  refine ⟨l,min (l+ε) (2⁻¹),h0,lt_min (by linarith) h1,by simp [one_div],heq,?_⟩
  rintro q ⟨hq,hq'⟩
  obtain ⟨huq,hqb⟩ := lt_min_iff.mp hq'
  have hq0 : 0 < q := h0.trans hq
  have hq1 : q < 1 := by linarith
  rw [← heq]
  refine ⟨binEntropy_strictMonoOn hl' ⟨hq0.le,hqb.le⟩ hq,fun hac => ?_⟩
  have hsub := hball (y := q) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]; linarith)
  exact hsub.not_ge ((mul_le_mul_of_nonneg_left (rate_ge_of_ac hl0 hu hq0 hq1 hac)
    (Nat.cast_nonneg n)).trans (rate_le hq0 hq1 lam n))

/-- The concrete five-letter collision of the note. -/
theorem golden_collision (h : lam^2 + lam^4 = 1) :
    ∃ x y : Fin 5 → Bool, x ≠ y ∧ value 5 lam x = value 5 lam y := by
  let x := ![true,false,false,false,false]
  let y := ![false,false,true,false,true]
  refine ⟨x,y,fun e => ?_,?_⟩
  · have h0 := congrFun e 0
    simp [x,y] at h0
  · norm_num [value,Information.digits,Fin.sum_univ_succ,x,y,dig]
    linarith

theorem golden_false_positives :
    ∃ lam : ℝ, 1/2 < lam ∧ lam < 1 ∧ lam^2 + lam^4 = 1 ∧
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r ≤ 1/2 ∧ binEntropy l = log lam⁻¹ ∧
      ∀ p ∈ Set.Ioo l r, log lam⁻¹ < binEntropy p ∧
        ¬ bernoulliConv lam p ≪ volume := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (3:ℝ)/4 ≤ 4/5)
    (f := fun t : ℝ => t^2+t^4) (by fun_prop) (show (1:ℝ) ∈ Set.Icc _ _ by norm_num)
  obtain ⟨x,y,hne,hxy⟩ := golden_collision he
  have hl : 1/2 < t := by linarith [ht.1]
  have hu : t < 1 := by linarith [ht.2]
  exact ⟨t,hl,hu,he,interval_of_collision hl hu hne hxy⟩

end
end Astra.Overlap
#print axioms Astra.Overlap.interval_of_collision
#print axioms Astra.Overlap.golden_false_positives
