import Renyi.FiMap

/-! # Lower counts for all multiples of a sufficiently large block -/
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

variable (C : Grouping A l m) {R : Law (Word α m)} {k : ℕ}

theorem on_multiples (A : Alphabet α)
    (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
    (hh : ∀ t : ℝ, 0 < t → b ≤ freeEnergy A l t + t*a)
    (hu : a < u) (hv : v < b-log β) (hv' : 0 < v) :
    ∃ m : ℕ, 0 < m ∧ ∀ᵐ x ∂volume.restrict (law A l).support, ∀ᶠ k : ℕ in atTop,
      exp (v*((m:ℝ)*k)) < ((heavy A l (m*k) (exp (-u*((m:ℝ)*k))) x).card : ℝ) := by
  have ht := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  obtain ⟨m,hm,C,R,hr,hcost,hrate,hac⟩ := tilt A hl hb ha hp hs hh hu
    (by linarith : v+log β < b) (by linarith)
  let B := Low.reweight C hr
  have hm0 := pow_ne_zero m hn
  have hm1 : |l^m| < 1 := by rw [abs_pow];exact pow_lt_one₀ (abs_nonneg _) ht hm.ne'
  have hh' : v*m < Many.rate B (l^m) - log |l^m|⁻¹ := by
    rw [abs_pow,hl,← inv_pow,inv_inv,log_pow]
    change _ < Many.rate B (l^m) at hrate
    linarith only [hrate]
  have h := many B hm0 hm1 hac hh' (selected C u) (selection C hr hcost)
  have he : (law B (l^m)).support = (law C.A (l^m)).support :=
    common_support rfl hm0 hm1
  rw [he] at h
  refine ⟨m,hm,?_⟩
  rw [signed_group C hm ht]
  apply length_transfer _ C.pos h
  intro x hx
  filter_upwards [hx] with k hk
  rw [mul_assoc] at hk
  exact hk.trans_le (Nat.cast_le.mpr (send_card C hm ht k x))

end
end Astra.Fibres
