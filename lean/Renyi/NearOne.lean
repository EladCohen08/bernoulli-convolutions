import Renyi.Nearby

/-! # Nearby orders on either side of the Shannon exponent -/
open Real MeasureTheory Filter Topology
open Complex (I)
namespace Astra.Low
open Many (Alphabet law)
open Orders (grouping grouped_law)
noncomputable section
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Alphabet α) {l β ρ : ℝ}

theorem positive_nearby (hb : 1 < β) :
    Nearby (law A β⁻¹) (min 1 (Many.rate A β⁻¹ / log β)) := by
  have h0 : 0 < β⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ hb
  constructor
  · intro b hh
    have hq : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q := self_mem_nhdsWithin
    have ht := (tendsto_const_nhds (x := (1:ℝ))).min ((Renyi.right_limit A h0 hu).div_const (log β))
    obtain ⟨q,hq',he⟩ := (hq.and (ht.eventually (eventually_gt_nhds hh))).exists
    exact ⟨q,_,hq',he,Orders.positive_dimension A hb hq'⟩
  intro b hh
  have ht := (tendsto_const_nhds (x := (1:ℝ))).min
    ((Many.entropy_limit A β⁻¹).div_const (log β))
  obtain ⟨m,hm,hm'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_lt_nhds hh))).exists
  have ht' := (tendsto_const_nhds (x := (1:ℝ))).min
    (((entropy_from_left A m β⁻¹).div_const (m:ℝ)).div_const (log β))
  have hq : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  obtain ⟨q,hq',hq0,hq1⟩ := (hq.and (((eventually_gt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds).and (ht'.eventually (eventually_lt_nhds hm')))).exists
  exact ⟨q,_,hq0,hq',(low_control A hb hq0.le hq' hm).trans_lt hq1,
    positive_dimension A hb hq0.le hq'⟩

theorem signed_nearby (hl : l ≠ 0) (hu : |l| < 1) :
    Nearby (law A l) (min 1 (Many.rate A l / log |l|⁻¹)) := by
  obtain ⟨C⟩ := grouping A l (show 0 < 2 by decide)
  have hp := sq_pos_of_ne_zero hl
  have hb : 1 < (l^2)⁻¹ := (one_lt_inv₀ hp).mpr (by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide))
  have hd := positive_nearby C.A hb
  rw [inv_inv,grouped_rate C (by decide),Nat.cast_ofNat,← sq_abs l,← inv_pow,log_pow,
    Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  rw [sq_abs] at hd
  rw [grouped_law C (by decide) hu hp]
  have ht := thick_inv C.A hb
  rw [inv_inv] at ht
  exact hd.affine ht _ C.pos

theorem imaginary_nearby (h : ρ ≠ 0) (hu : ρ^2 < 1) :
    Nearby (Planar.law A (ρ*I)) (2 * min 1 (Many.rate A (-(ρ^2)) / log (ρ^2)⁻¹)) := by
  have hp := sq_pos_of_ne_zero h
  have hl := neg_ne_zero.mpr hp.ne'
  have hu' : |-(ρ^2)| < 1 := by rwa [abs_neg,abs_of_pos hp]
  have ht := thick_law A hl hu'
  have hd := signed_nearby A hl hu'
  rw [abs_neg,abs_of_pos hp] at hd
  rw [Planar.imaginary_law A hu]
  exact (hd.prod_self ht).map (ht.prod ht) (by unfold Planar.plane; fun_prop)
    (by positivity) (by positivity) (Planar.plane_inv_lip h) (Planar.plane_lip ρ)

end
end Astra.Low
#print axioms Astra.Low.signed_nearby
#print axioms Astra.Low.imaginary_nearby
