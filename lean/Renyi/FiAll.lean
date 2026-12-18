import Renyi.FiBlock
import Renyi.FiTrim

/-! # A uniform lower bound on extendible heavy positions at every large depth -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

open Many (seqLaw letterLaw first)
open Renyi (atoms weight)
variable {q t x y u v : ℝ}

lemma all_indices (hl : l ≠ 0) (hu : |l| < 1) (hm : 0 < m)
    (ha : a < u) (hb : v < b) (hb' : 0 < b)
    (h : ∀ᶠ k : ℕ in atTop,
      exp (b*((m:ℝ)*k)) < ((heavy A l (m*k) (exp (-a*((m:ℝ)*k))) x).card : ℝ)) :
    ∀ᶠ n : ℕ in atTop, exp (v*n) < ((heavy A l n (exp (-u*n)) x).card : ℝ) := by
  let C := (∑ i ∈ Iic m, ((atoms A l i).card:ℝ))+1
  have hC : 0 < C := by unfold C;positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (N*m),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr ha)).eventually_ge_atTop (|a| * m),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hb)).eventually_ge_atTop (log C)]
    with n hn hn' hn''
  let k := n/m+1
  let d := m*k-n
  have hk : N ≤ k := ((Nat.le_div_iff_mul_le hm).mpr hn).trans (Nat.le_succ _)
  have hn0 := Nat.div_add_mod n m
  have hd : d ≤ m := by unfold d k; rw [mul_add,mul_one]; omega
  have he : m*k = n+d := by
    have := Nat.mod_lt n hm
    unfold d k
    rw [mul_add,mul_one]
    omega
  have hh := hN k hk
  rw [← Nat.cast_mul,he,Nat.cast_add] at hh
  have h1 : exp (-u*n) ≤ exp (-a*((n:ℝ)+d)) := by
    have h' := (mul_le_mul_of_nonneg_right (le_abs_self a) (Nat.cast_nonneg d)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (abs_nonneg a))
    exact exp_le_exp.mpr (by linarith only [hn',h'])
  have h2 : exp (v*n)*C ≤ exp (b*((n:ℝ)+d)) := by
    rw [← exp_log hC,← exp_add]
    exact exp_le_exp.mpr (by linarith only [hn'',mul_nonneg hb'.le (Nat.cast_nonneg (α := ℝ) d)])
  have h3 : ((atoms A l d).card : ℝ) ≤ C :=
    (single_le_sum (f := fun i => ((atoms A l i).card:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_Iic.mpr hd)).trans (le_add_of_nonneg_right zero_le_one)
  have h4 := Nat.cast_le (α := ℝ) |>.mpr (trim_card (A := A) hl hu n d x h1)
  rw [Nat.cast_mul] at h4
  exact lt_of_mul_lt_mul_right ((h2.trans_lt hh).trans_le
    (h4.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))) hC.le

theorem heavy_lower (A : Alphabet α)
    (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
    (hh : ∀ t : ℝ, 0 < t → b ≤ freeEnergy A l t + t*a)
    (hf : log β < b) (hu : a < u) (hv : v < b-log β) :
    ∀ᵐ x ∂volume.restrict (law A l).support, ∀ᶠ n : ℕ in atTop,
      exp (v*n) < ((heavy A l n (exp (-u*n)) x).card : ℝ) := by
  obtain ⟨u',hu',hu''⟩ := exists_between hu
  obtain ⟨v',hv',hv''⟩ := exists_between (max_lt hv (sub_pos.mpr hf))
  obtain ⟨m,hm,h⟩ := on_multiples A hl hb ha hp hs hh hu' hv'' (max_lt_iff.mp hv').2
  have ht := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  filter_upwards [h] with x hx using all_indices hn ht hm hu''
    (max_lt_iff.mp hv').1 (max_lt_iff.mp hv').2 hx

#print axioms heavy_lower

end
end Astra.Fibres
