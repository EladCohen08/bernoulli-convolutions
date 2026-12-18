import Renyi.MRep
import Renyi.MCompare

/-! # Excluding overly heavy balls using independent blocks -/
open Real MeasureTheory Finset Filter Topology Metric
open scoped Classical
namespace Astra.Stationary.Path
open Orders Square
open Many (Word val first)
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l : ℝ} (U : Path T l α)
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {a b c η δ s K : ℝ}

lemma transfer_ball (C : Grouping U.A l m) (hm : 0 < m)
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (x : Ω) {y : ℕ → Word α m}
    (hy : first k y = first k (U.pathWord m x)) :
    (U.image P).real (closedBall (U.project x) ((l^m)^k)) ≤
      (U.image P).real (closedBall (draw C y) ((1 + 1/(1-l) + width C)*(l^m)^k)) := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  have h1 := U.tail (m*k) x
  have h2 := draw_tail C U.pos (pow_lt_one₀ U.pos.le U.lt hm.ne') k y
  rw [hy,U.read_pathWord C] at h2
  rw [pow_mul] at h1
  rw [mem_closedBall] at hz ⊢
  linarith [dist_triangle z (U.project x) (draw C y),
    dist_triangle (U.project x) (U.code.read (m*k) x) (draw C y),
    dist_comm (draw C y) (U.code.read (m*k) x)]

lemma exclude (hm : 0 < m) (he : 0 < η) (hc : 0 ≤ c) (hs : 0 < s)
    (hz : η*exp (b*m) ≤ (U.code.common P c m).card)
    (hv : c*m + log 2 + U.code.size*m*δ ≤ (b+s)*m)
    (hK : 0 < K) (hk : Many.ListBound U.A l (val U.A m l) K)
    (ha : a+4*s < -log l) (hb : (a+4*s)*m < b*m - log (2/η) - log K) :
    ∀ᵐ x ∂P, (∀ k : ℕ, visits (T^[m]) (U.missed P c m) k x ≤ k*δ) →
      (∀ᶠ n : ℕ in atTop, U.code.mass P n (U.code.read n x) < exp (-(b*n))) →
      ∀ᶠ k : ℕ in atTop, (U.image P).real (closedBall (U.project x) ((l^m)^k)) <
        exp (-(a*m*k)) := by
  obtain ⟨C⟩ := grouping U.A l hm
  obtain ⟨R,hR,hr,hw⟩ := U.obtain_law he hc hz
  have hu := pow_lt_one₀ U.pos.le U.lt hm.ne'
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨d,hd,hd'⟩ := reference_dimension C hR U.pos hu hK hk (by positivity) hr
    (a := a*m + 4*(s*m)) (by rw [log_pow]; linarith [mul_lt_mul_of_pos_right ha hm'])
    (by linarith)
  let E (k : ℕ) := {x | visits (T^[m]) (U.missed P c m) k x ≤ k*δ ∧
    U.code.mass P (m*k) (U.code.read (m*k) x) < exp (-(b*m*k)) ∧
    exp (-(a*m*k)) ≤ (U.image P).real (closedBall (U.project x) ((l^m)^k))}
  have hW : 0 < 1+1/(1-l)+width C :=
    add_pos (add_pos one_pos (one_div_pos.mpr (sub_pos.mpr U.lt))) (width_pos C hu)
  have H : ∀ᵐ x ∂P, ∀ᶠ k in atTop, x ∉ E k := by
    refine cross_bc (U.image P) hd (pow_pos U.pos m) hu hW (mul_pos hs hm') hd' ?_
    intro k
    refine project_compare C hR U.code k (exp_pos _).le (mass_test_meas _ _ _) ?_
    intro x hx
    refine ⟨_,U.read_pathWord C k x,hx.2.1.le.trans ?_,fun y hy =>
      hx.2.2.trans (U.transfer_ball C hm P k x hy)⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (U.weight_pathWord hw hv k hx.1) (exp_pos _).le)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  filter_upwards [H] with x hx hv' hm''
  have ht : Tendsto (fun k => m*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hm) tendsto_id
  filter_upwards [hx,ht.eventually hm''] with k hk' hn
  rw [Nat.cast_mul,← mul_assoc] at hn
  exact lt_of_not_ge (fun h => hk' ⟨hv' k,hn,h⟩)

end
end Astra.Stationary.Path
