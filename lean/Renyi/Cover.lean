import Renyi.High

/-! # Local comparisons on enlarged intervals imply a global bound -/
open MeasureTheory Metric Filter
open scoped ENNReal Classical
namespace Astra.Renyi
noncomputable section

lemma compare_cover {μ : Measure ℝ} [IsProbabilityMeasure μ] {E H : Set ℝ}
    (hH : MeasurableSet H) {c : ℝ} (hc : 0 ≤ c)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (R : ℝ) (hb : ∀ n, r n ≤ R)
    (h : ∀ᵐ x ∂μ, x ∈ E → ∃ n, μ.real (closedBall x (4*r n) ∩ E) ≤
      c * μ.real (closedBall x (r n) ∩ H)) :
    μ.real E ≤ c * μ.real H := by
  let X (b : ℝ × ℕ) := b.1
  let d (b : ℝ × ℕ) := r b.2
  let B (b : ℝ × ℕ) := closedBall (X b) (d b)
  let W (b : ℝ × ℕ) := closedBall (X b) (4*d b)
  let T := {b | μ.real (W b ∩ E) ≤ c * μ.real (B b ∩ H)}
  obtain ⟨U,hu,hd,hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    T X d R (fun b _ => hb b.2) 4 (by norm_num)
  have hcount : U.Countable := hd.countable_of_nonempty_interior fun b _ =>
    ⟨X b,ball_subset_interior_closedBall (mem_ball_self (hr b.2))⟩
  have : Countable U := hcount.to_subtype
  have sub : E ≤ᵐ[μ] ⋃ b : U, W b ∩ E := by
    filter_upwards [h] with x hx
    intro hx'
    obtain ⟨n,hn⟩ := hx hx'
    obtain ⟨b,hb',hsub⟩ := hcover (x,n) hn
    exact Set.mem_iUnion.mpr ⟨⟨b,hb'⟩,hsub (mem_closedBall_self (hr n).le),hx'⟩
  have hdisj : Pairwise (Function.onFun Disjoint (fun b : U => B b ∩ H)) := by
    intro i j hne
    exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (hd i.property j.property (fun he => hne (Subtype.ext he)))
  have hlocal (b : U) : μ (W b ∩ E) ≤ ENNReal.ofReal c * μ (B b ∩ H) := by
    have hj := ENNReal.ofReal_le_ofReal (show μ.real (W b ∩ E) ≤ c * μ.real (B b ∩ H)
      from hu b.property)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_mul hc,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hj
  have hsum : μ E ≤ ENNReal.ofReal c * μ H := by
    refine le_trans (measure_mono_ae sub) ((measure_iUnion_le _).trans
      ((tsum_le_tsum hlocal).trans ?_))
    rw [ENNReal.tsum_mul_left,← measure_iUnion hdisj
      (fun b => measurableSet_closedBall.inter hH)]
    exact mul_le_mul_right (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)) _
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hsum
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hreal

end
end Astra.Renyi
#print axioms Astra.Renyi.compare_cover
