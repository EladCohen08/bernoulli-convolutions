import Renyi.CSpread

/-! # Fractional Fourier integrability by interleaving -/
open Real Finset MeasureTheory Filter Topology
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet law)
open Orders (Grouping)
noncomputable section

lemma power_cover {m k : ℕ} {s x : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hk' : 2*(m:ℝ) ≤ s*k) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (y : ℕ → ℝ)
    (he : x^m ≤ ∏ j ∈ range k, y j) :
    x^s ≤ ∑ j ∈ range k, (y j)^2 := by
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0,zero_rpow hs.ne']
    exact sum_nonneg fun _ _ => sq_nonneg _
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ x^s)
    (sum_nonneg fun _ _ => sq_nonneg _) hk.ne').mp
  rw [← Real.rpow_mul_natCast hx]
  have hh : x^(2*(m:ℝ)) = (x^m)^2 := by
    rw [mul_comm,Real.rpow_natCast_mul hx,Real.rpow_two]
  refine (Real.rpow_le_rpow_of_exponent_ge h0 hx' hk').trans ?_
  rw [hh]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [← prod_pow]
  refine le_trans (prod_le_prod₀ (g := fun _ => ∑ j ∈ range k, (y j)^2)
    (fun _ _ => sq_nonneg _) (fun i hi => single_le_sum (fun _ _ => sq_nonneg _) hi)) ?_
  rw [prod_const,card_range]

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l s : ℝ} {m k : ℕ} (B : Grouping A l m)

lemma translate_cover (hl : 0 < l) (hu : l < 1) (hk : 0 < k)
    (hs : 0 < s) (hk' : 2*(m:ℝ) ≤ s*k) (t : ℝ) :
    ‖charFun (law A l) t‖^s ≤
      ∑ j ∈ range k, ‖charFun (law B.A (l^k)) ((B.b*l^j)*t)‖^2 := by
  refine power_cover hk hs hk' (norm_nonneg _) (norm_charFun_le_one (μ := law A l) t)
    (fun j => ‖charFun (law B.A (l^k)) ((B.b*l^j)*t)‖) ?_
  have ht := tendsto_finsetProd (range k) (fun j _ =>
    (Many.tendsto_prod_charFun B.A (pow_pos hl k).le
      (pow_lt_one₀ hl.le hu hk.ne') ((B.b*l^j)*t)).norm)
  apply ge_of_tendsto' ht
  intro n
  simp only [show ∀ j : ℕ, B.b*l^j*t = B.b*(t*l^j) from fun j => by ring]
  exact spread_lower B hl hu k n t

theorem spread_integral (hl : 0 < l) (hu : l < 1) (hk : 0 < k)
    (hs : 0 < s) (hk' : 2*(m:ℝ) ≤ s*k)
    (he : Square.LogEnergy (law B.A (l^k))) (v : ℝ) :
    Integrable (fun t => (1+log (2+|t|))^v * ‖charFun (law A l) t‖^s) := by
  let Y (j : ℕ) := (law B.A (l^k)).map (fun x => (B.b*l^j)*x)
  have hp := B.pos
  have hY (j : ℕ) : Square.LogEnergy (Y j) := scaled_energy he (by positivity)
  have hi := integrable_finsetSum (range k) (fun j _ => hY j v)
  have ht : Continuous (fun t => (1+log (2+|t|))^v * ‖charFun (law A l) t‖^s) :=
    (Square.continuous_logWeight _).mul (continuous_charFun.norm.rpow_const
      (fun _ => Or.inr hs.le))
  refine hi.mono' ht.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  dsimp only [Y]
  have hc := zero_lt_one.trans_le (Square.logWeight_one t)
  rw [Real.norm_of_nonneg (by positivity),← mul_sum]
  simp only [charFun_map_mul]
  exact mul_le_mul_of_nonneg_left (translate_cover B hl hu hk hs hk' t) (by positivity)

/-- All real powers of the logarithm are allowed. The exponent s of the
Fourier transform need not be an integer and may be smaller than one. -/
theorem fourier_moments (A : Alphabet α) {β : ℝ}
    (hb : 1 < β) (ha : IsAlgebraic ℚ β) (hp : ¬ IsPisot β) (hd : ¬ IsSalem β)
    (hs : 0 < s) (hs' : s ≤ 2)
    (hg : 2 * log β < s * Renyi.h A β⁻¹ 2) (v : ℝ) :
    Integrable (fun t => (1+log (2+|t|))^v * ‖charFun (law A β⁻¹) t‖^s) := by
  have hl : 0 < β⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ hb
  obtain ⟨m,k,hm,hmk,ht,he,hw⟩ := select_subseries A hl hu
    (by rw [inv_inv]; exact ⟨hp,hd⟩) (q := 2) (by norm_num) hs hs' (by rwa [inv_inv])
  have hk := hm.trans_le hmk
  obtain ⟨B⟩ := Orders.grouping A β⁻¹ hm
  have hβ := (one_lt_inv₀ (pow_pos hl k)).mpr (pow_lt_one₀ hl.le hu hk.ne')
  have hE := Square.square_and_log B.A hβ (ha.inv.pow k).inv he.1 he.2
  rw [inv_inv] at hE
  exact spread_integral B hl hu hk hs ht (hE (hw B)).2 v

end
end Astra.Regularity
#print axioms Astra.Regularity.fourier_moments
