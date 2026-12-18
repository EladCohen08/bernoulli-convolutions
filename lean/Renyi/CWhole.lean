import Renyi.CSelect
import Renyi.CJoinWave

/-! # Continuity using only the entropy of the full sum -/
open Real MeasureTheory Filter Finset
open scoped Classical
namespace Astra.Regularity
open Many (Alphabet law)
open Orders (Grouping)
open Renyi (h)
noncomputable section

lemma RapidFourier.mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : RapidFourier μ) (hb : ∀ x, ‖charFun ν x‖ ≤ ‖charFun μ x‖) : RapidFourier ν := by
  intro k
  refine (h k).mono' ((weight_continuous k).mul continuous_charFun.norm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  change ‖cost k x * ‖charFun ν x‖‖ ≤ cost k x * ‖charFun μ x‖
  have hc := zero_le_one.trans (cost_ge k x)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb _) hc

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {A : Alphabet α} {l : ℝ} {m n : ℕ}

lemma two_useful_pieces (B : Grouping A l m) (C : Grouping A l n)
    (D : Grouping A l (m+m)) (E : Grouping A l (m+m+n))
    (hl : 0 < l) (hu : l < 1) (hm : 0 < m)
    (he : Square.LogEnergy (law B.A (l^(m+m+n)))) :
    RapidFourier (law A l) := by
  let r := l^(m+m+n)
  have hr : 0 < r := by unfold r; positivity
  have hv : r < 1 := pow_lt_one₀ hl.le hu (by omega)
  let L := (D.b/E.b)*E.b
  have hp : 0 < L := by unfold L; have := E.pos; have := D.pos; positivity
  have hb := B.pos
  have hd := D.pos
  have h1 := scaled_energy he (show (B.b/D.b)*L ≠ 0 by positivity)
  have h2 := scaled_energy he (show (l^m*B.b/D.b)*L ≠ 0 by positivity)
  refine (log_product h1 h2).mono fun x => ?_
  rw [group_norm E hl hu (by omega), (combine D C E).norm_char hr hv,
    (combine B B D).norm_char hr hv, charFun_conv,charFun_map_mul,charFun_map_mul,norm_mul]
  simp only [mul_assoc,L]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one (μ := law C.A r) _)

/-- The collision entropy of the original law suffices. Neither absence of
overlaps nor a restriction on the powers of the base is needed. -/
theorem continuous_of_entropy (A : Alphabet α) {β : ℝ}
    (hb : 1 < β) (ha : IsAlgebraic ℚ β) (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
    (hg : 2*log β < h A β⁻¹ 2) :
    RapidFourier (law A β⁻¹) ∧ RapidDensity (law A β⁻¹) := by
  have hu := inv_lt_one_of_one_lt₀ hb
  have hl : 0 < β⁻¹ := by positivity
  have he : Escapes β⁻¹⁻¹ := by rw [inv_inv]; exact ⟨hp,hs⟩
  obtain ⟨m,n,hm,hn,_,he',ht⟩ := choose_period (A := A) (q := 2) he
    (by rwa [inv_inv]) (by norm_num) (by rwa [inv_inv])
  obtain ⟨B⟩ := Orders.grouping A β⁻¹ hm
  obtain ⟨C⟩ := Orders.grouping A β⁻¹ hn
  obtain ⟨D⟩ := Orders.grouping A β⁻¹ (show 0 < m+m by omega)
  obtain ⟨E⟩ := Orders.grouping A β⁻¹ (show 0 < m+m+n by omega)
  have hβ : 1 < (β⁻¹^(m+m+n))⁻¹ :=
    (one_lt_inv₀ (by positivity)).mpr (pow_lt_one₀ hl.le hu (by omega))
  have hx := Square.square_and_log B.A hβ (ha.inv.pow _).inv he'.1 he'.2
  rw [inv_inv] at hx
  have hw := two_useful_pieces B C D E hl hu hm (hx (ht B)).2
  have h0 := (Square.square_and_log A hb ha hp hs
    (lt_trans (by linarith [log_pos hb]) hg)).1.1
  exact ⟨hw,hw.density h0⟩

end
end Astra.Regularity
#print axioms Astra.Regularity.continuous_of_entropy
