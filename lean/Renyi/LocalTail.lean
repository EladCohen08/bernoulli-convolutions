import Renyi.High

/-! # Local density bounds using one generation of cylinders -/
open MeasureTheory Real Finset Metric Filter Topology
open scoped Classical ENNReal
namespace Astra.Renyi
open Many
noncomputable section

def radius (l : ℝ) (m : ℕ) := l^m * (1/(1-l))

lemma radius_pos {l : ℝ} (hl : 0 < l) (hu : l < 1) (m : ℕ) : 0 < radius l m :=
  mul_pos (pow_pos hl _) (one_div_pos.mpr (sub_pos.mpr hu))

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l t v D : ℝ}

lemma local_piece (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume)
    (m : ℕ) (b x : ℝ) (hv : 0 ≤ v) {E : Set ℝ} (hme : MeasurableSet E)
    (he : E ⊆ closedBall x (4*radius l m)) :
    (law A l).real ((fun y => b+l^m*y) ⁻¹' E) ≤
      (v * ((l^m)⁻¹ * volume.real E) + F (law A l) v) *
      (law A l).real ((fun y => b+l^m*y) ⁻¹' closedBall x (6*radius l m)) := by
  let P := fun y => b+l^m*y
  have hs := support_bound A hl hu
  by_cases h : ∃ y, |y| ≤ 1/(1-l) ∧ P y ∈ E
  · obtain ⟨y,hy,hyE⟩ := h
    have hh : (law A l).real (P ⁻¹' closedBall x (6*radius l m)) = 1 := by
      refine le_antisymm measureReal_le_one ?_
      rw [← probReal_univ (μ := law A l)]
      apply real_le_of_ae
      filter_upwards [hs] with z hz
      intro _
      have hzy : dist (P z) (P y) ≤ 2 * radius l m := by
        rw [Real.dist_eq]
        unfold P radius
        rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (pow_pos hl m)]
        refine (mul_le_mul_of_nonneg_left (abs_sub z y) (pow_pos hl m).le).trans ?_
        linarith only [mul_le_mul_of_nonneg_left (add_le_add hz hy) (pow_pos hl m).le]
      exact mem_closedBall.mpr ((dist_triangle (P z) (P y) x).trans
        ((add_le_add hzy (mem_closedBall.mp (he hyE))).trans_eq (by ring)))
    change (law A l).real (P ⁻¹' E) ≤ _ * (law A l).real (P ⁻¹' _)
    rw [hh,mul_one]
    have vol : volume (P ⁻¹' E) = ENNReal.ofReal (l^m)⁻¹ * volume E :=
      Overlap.volume_affine _ (pow_pos hl m) _ _
    have he' : volume E ≠ ∞ := measure_ne_top_of_subset he (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
    have hv' : volume (P ⁻¹' E) ≠ ∞ := by rw [vol]; finiteness
    have hi := cut_global ha (hme.preimage (by unfold P; fun_prop)) hv' hv
    rwa [measureReal_def (μ := volume) (s := P ⁻¹' E),vol,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (by positivity)] at hi
  · have hh : (law A l).real (P ⁻¹' E) ≤ (law A l).real ∅ := by
      apply real_le_of_ae
      filter_upwards [hs] with y hy
      exact fun hy' => (h ⟨y,hy,hy'⟩).elim
    rw [measureReal_empty] at hh
    exact hh.trans (mul_nonneg (add_nonneg
      (mul_nonneg hv (mul_nonneg (by positivity) measureReal_nonneg)) (F_nn _ _))
      measureReal_nonneg)

theorem local_cut (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume)
    (m : ℕ) (x : ℝ) (hv : 0 ≤ v) {E : Set ℝ} (hme : MeasurableSet E)
    (he : E ⊆ closedBall x (4*radius l m)) :
    (law A l).real E ≤ (v * ((l^m)⁻¹ * volume.real E) + F (law A l) v) *
      (law A l).real (closedBall x (6*radius l m)) := by
  rw [pieces A hl hu m hme,pieces A hl hu m measurableSet_closedBall,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_left_comm _ ((letters A m).wt u)]
  exact mul_le_mul_of_nonneg_left (local_piece A hl hu ha m _ _ hv hme he) (positive A m u).le

/-- Compare the very high part of an enlarged ball with the moderately
high part of the ball itself. D bounds the mass in a sixfold dilation. -/
theorem local_high (hl : 0 < l) (hu : l < 1) (ha : law A l ≪ volume)
    (m : ℕ) (x : ℝ) (ht : 0 < t) (hv : 0 < v) (hD : 0 < D)
    (h0 : 4*t*radius l m < (law A l).real (closedBall x (radius l m)))
    (h1 : (law A l).real (closedBall x (6*radius l m)) ≤ D*t*radius l m) :
    (law A l).real (closedBall x (4*radius l m) ∩ high (law A l) (2*D*(1/(1-l))*v*t)) ≤
      D * F (law A l) v * (law A l).real (closedBall x (radius l m) ∩ high (law A l) t) := by
  let μ := law A l
  let E := closedBall x (4*radius l m) ∩ high μ (2*D*(1/(1-l))*v*t)
  have he : E ⊆ closedBall x (4*radius l m) := Set.inter_subset_left
  have hm : MeasurableSet E := measurableSet_closedBall.inter (high_meas _ _)
  have hb := density_lower ha hm (measure_ne_top_of_subset he (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top))
    (show E ⊆ high μ (2*D*(1/(1-l))*v*t) from Set.inter_subset_right)
  have hb' := (local_cut A hl hu ha m x hv.le hm he).trans
    (mul_le_mul_of_nonneg_left h1 (add_nonneg
      (mul_nonneg hv.le (mul_nonneg (by positivity) measureReal_nonneg)) (F_nn _ _)))
  have hh := cut (S := closedBall x (radius l m)) ha measurableSet_closedBall
    (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top) ht.le
  rw [Real.volume_real_closedBall (radius_pos hl hu m).le] at hh
  have heq : v * ((l^m)⁻¹ * volume.real E) * (D*t*radius l m) =
      D*(1/(1-l))*v*t * volume.real E := by
    unfold radius
    have := pow_pos hl m
    field_simp
  rw [add_mul,heq] at hb'
  have he' : 2*t*radius l m ≤ μ.real (closedBall x (radius l m) ∩ high μ t) := by
    unfold μ
    linarith only [hh,h0]
  have ht' := mul_le_mul_of_nonneg_left he' (mul_nonneg hD.le (F_nn μ v))
  change μ.real E ≤ _
  unfold μ at *
  linarith only [hb,hb',ht']

end
end Astra.Renyi
#print axioms Astra.Renyi.local_high
