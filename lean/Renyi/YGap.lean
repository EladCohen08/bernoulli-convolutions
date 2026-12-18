import Renyi.YDif

/-! # The entropy drop also holds after reversing the orientation -/
open Finset Real
open scoped Classical
namespace Astra.Oriented
open Square Orders Spacing
open MeasureTheory Topology
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β l δ t : ℝ} {m n : ℕ}

lemma floor_of_size {K : ℝ} (h : Size A β K) {q : ℝ} (hq : 1 < q) :
    log β ≤ Renyi.h A β⁻¹ q := by
  have hp := zero_lt_one.trans h.base
  have hlim : Tendsto (fun n : ℕ => log β - 16*K/n) atTop (𝓝 (log β)) := by
    simpa using (tendsto_const_nhds (x := log β) (f := atTop (α := ℕ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := 16*K))
  apply le_of_tendsto_of_tendsto hlim (Renyi.h_limit _ _ hq)
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨z,hz,he⟩ := topAtom_mem A β⁻¹ n
  have hl := h.peak hz
  rw [he,← log_le_iff_le_exp (mul_pos (pow_pos hp n) (topAtom_pos ..)),
    log_mul (by positivity) (topAtom_pos ..).ne',log_pow] at hl
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  linarith only [(topAtom_sandwich A β⁻¹ hq n).1,hl]

variable [MeasurableSpace α] [MeasurableSingletonClass α] (C : Grouping A l 2)

lemma pair_l (hl : |l| = β⁻¹) : l^2 = (β^2)⁻¹ := by rw [← sq_abs,hl,inv_pow]

lemma gap_pair (hl : |l| = β⁻¹) (hg : Gap A β δ) : Gap C.A (β^2) (δ/C.b) := by
  intro n x y ht
  let s := val C.A n ((β^2)⁻¹) x - val C.A n ((β^2)⁻¹) y
  obtain ⟨⟨u,v⟩,he⟩ := (diff_pair C n s).mpr ⟨(x,y),by rw [pair_l hl];rfl⟩
  rw [hl] at he
  change val A (2*n) β⁻¹ u - val A (2*n) β⁻¹ v = C.b*s at he
  have hh := hg (2*n) u v (by
    rw [he,pow_mul,abs_mul,abs_of_pos C.pos,mul_left_comm]
    rw [lt_div_iff₀' C.pos] at ht
    exact ht)
  rw [hh,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left C.pos.ne')

lemma no_gap (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
    (hac : Many.law C.A ((β^2)⁻¹) ≪ volume) : ∀ ρ, 0 < ρ → ¬ Gap A β ρ := by
  intro ρ hr hg
  have hb' : 1 < β^2 := one_lt_pow₀ hb (by decide)
  obtain ⟨K,hK,hc⟩ := (gap_pair C hl hg).count hb' (div_pos hr C.pos)
  have hsize : Size C.A (β^2) K := ⟨hb',hK,hc,threshold C.A hb' hac⟩
  have hh := floor_of_size hsize (by norm_num : (1:ℝ) < 2)
  rw [← pair_l hl,grouped_h C (by decide) (by norm_num : (1:ℝ)<2),
    ← collision_rate_abs A l,hl,log_pow,Nat.cast_ofNat] at hh
  obtain ⟨P,hP⟩ := base_exists hb ha hp hs
  linarith only [hh,entropy_drop hg hr hP,Renyi.h_le_Shannon A β⁻¹ (by norm_num : (1:ℝ)<2)]

end
end Astra.Oriented
