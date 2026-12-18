import Renyi.SqBall
import Renyi.Spectrum
import Many.Height

/-! # The square integrability theorem

The sufficiency direction uses a fine-scale inequality only on an
unbounded sequence of lengths. The threshold is exact for all finite
algebraic digit sets and for real positions with exponential separation
of the distinct finite values along any subsequence.
-/
open MeasureTheory Real Filter Topology Polynomial
namespace Astra.Square
open Many (Alphabet law)
open Renyi (HasDensityIn radius radius_pos)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {β l : ℝ} {Q : ℕ}

lemma rad_le (hq : Period β Q) (hb : 1 < β) (n : ℕ) :
    radius β⁻¹ n + 2 * radius β⁻¹ n ≤ 1/(β^n * angle Q) := by
  have h0 : 0 < β := by linarith
  have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  have he := angle_pos hq.pos
  unfold radius
  rw [inv_pow]
  have hx := hq.small
  field_simp at hx ⊢
  linarith [mul_pos h0 he]

lemma radius_limit (hl : 0 < l) (hu : l < 1) : Tendsto (radius l) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (radius_pos hl hu)⟩
  change Tendsto (fun n : ℕ => radius l n) atTop (𝓝 0)
  simpa only [radius,zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hu).mul_const (1/(1-l))

lemma base_exists (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    ∃ F : ℤ[X], Fourier.AlgBase β F := by
  obtain ⟨P,hir,hpP,hz⟩ := integer_polynomial ha
  have he : aeval β P = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    change (IsScalarTower.toAlgHom ℤ ℝ ℂ) (aeval β P) = 0
    rw [← aeval_algHom_apply]
    exact (mem_aroots.mp hz).2
  exact ⟨P,hb,hir,hpP,he,mahler_gap hb hpP hz
    (fun h => hp ⟨hb,P,hir,hz,h⟩) (fun h => hs ⟨hb,P,hir,hz,h⟩)⟩

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma integrable_of_energy (hb : 1 < β) (hq : Period β Q) (h : EnergyBound A β Q) :
    HasDensityIn (law A β⁻¹) 2 := by
  have h0 : 0 < β := by linarith
  have hl : 0 < β⁻¹ := by positivity
  have hu := inv_lt_one_of_one_lt₀ hb
  obtain ⟨K,hK,he⟩ := pairs_of_energy A hb h
  apply density_of_ball_bound (K := K) (by norm_num) (radius_pos hl hu) (radius_limit hl hu)
  intro n
  have hr := radius_pos hl hu n
  refine (ratio_square A hl hu n hr).trans ?_
  specialize he n
  rw [← collision_grid A hq n h0] at he
  apply (div_le_iff₀ (by positivity)).mpr
  refine (collision_mono A β⁻¹ n (rad_le hq hb n)).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos h0 n)
  refine he.trans ?_
  have h1 : 1 ≤ β^n*(2*radius β⁻¹ n) := by
    have hd := sub_pos.mpr hu
    unfold radius
    rw [inv_pow]
    field_simp
    linarith
  convert mul_le_mul_of_nonneg_left h1 hK.le using 1 <;> ring

theorem square_of_fine (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hf : FinePairs A β) :
    HasDensityIn (law A β⁻¹) 2 := by
  obtain ⟨_,ha'⟩ := base_exists hb ha hp hs
  obtain ⟨_,hq⟩ := period_exists hb
  exact integrable_of_energy A hb hq (energy_of_fine A ha' hq hf)

theorem square_of_gap (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hd : OftenSeparated A β⁻¹)
    (hg : log β < Renyi.h A β⁻¹ 2) : HasDensityIn (law A β⁻¹) 2 :=
  square_of_fine A hb ha hp hs (fine_of_gap A hd hg)

theorem square_iff_often (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hd : OftenSeparated A β⁻¹) :
    HasDensityIn (law A β⁻¹) 2 ↔ log β < Renyi.h A β⁻¹ 2 :=
  ⟨Renyi.strict_real_digits A hb hu ha hp hs (by norm_num),square_of_gap A hb ha hp hs hd⟩

theorem square_iff (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) (hd : ∀ i, IsAlgebraic ℚ (A.d i)) :
    HasDensityIn (law A β⁻¹) 2 ↔ log β < Renyi.h A β⁻¹ 2 :=
  square_iff_often A hb hu ha hp hs (often A _ (Many.separated A ha.inv hd))

end
end Astra.Square
#print axioms Astra.Square.square_of_fine
#print axioms Astra.Square.square_iff
