import Renyi.GUniform
import Renyi.GMonic
import Renyi.GConjugate

/-! # Separated integer words at arbitrarily large powers -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Polynomial
variable {a : ℝ} {L : ℕ}

def Reserve (B : ℝ) := ∃ K : ℕ, B < K ∧ Distinct K B⁻¹

lemma obstruction (ha : 1 < a) (hal : IsAlgebraic ℚ a) (hL : 0 < L) (hB : 2 < a^L)
    (h : ¬Reserve (a^L)) :
    IsIntegral ℤ a ∧ ∀ z : ℂ, aeval z (minpoly ℤ a) = 0 → 4 ≤ ‖z‖^L →
      z^L = (a:ℂ)^L := by
  let N := ⌊a^L⌋₊
  have ht : a^L < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ)<N by linarith)
  have hk : ((N+1:ℕ):ℝ) ≤ a^L+1 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by linarith : 0 ≤ a^L)) _
  have hb : ¬∀ n, Function.Injective (integerVal (N+1) (a^L)⁻¹ n) :=
    fun hi => h ⟨N+1,by simpa using ht,of_injective hn (hal.pow _).inv hi⟩
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨n,u,v,he,hne⟩ := hb
  obtain ⟨m,x,y,hm⟩ := relation hB hk hne (by rw [row_eq,he,sub_self])
  obtain ⟨hi,ht'⟩ := transfer ha hL hm
  refine ⟨hi,fun z hz hl => ?_⟩
  have hu : 1 < ‖z‖ := by
    by_contra! he
    linarith [pow_le_one₀ (norm_nonneg z) he (n := L)]
  rw [← Complex.ofReal_pow]
  exact of_not_not (fun he => impossible hB hk (by rwa [norm_pow]) he hm (ht' z hz hu))

theorem powers (ha : 1 < a) (hal : IsAlgebraic ℚ a) (hp : ¬ IsPisot a) (hs : ¬ IsSalem a) :
    ∃ᶠ L : ℕ in atTop, Reserve (a^L) := by
  by_contra he
  have hh : ∀ᶠ L : ℕ in atTop, ¬Reserve (a^L) := not_frequently.mp he
  have ht := hh.and ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually (eventually_gt_atTop (2:ℝ))))
  obtain ⟨m,hm,hm',hm''⟩ := ht.exists
  obtain ⟨z,hz,hu,hne⟩ := Overlap.expanding ha (obstruction ha hal hm' hm'' hm).1 hp hs
  have ht' := ht.and ((tendsto_pow_atTop_atTop_of_one_lt hu).eventually (eventually_ge_atTop 4))
  obtain ⟨L,hL⟩ := eventually_atTop.mp ht'
  have hpow (k : ℕ) (hk : L ≤ k) : z^k = (a:ℂ)^k := by
    obtain ⟨⟨h,hn,hk'⟩,hl⟩ := hL k hk
    exact (obstruction ha hal hn hk' h).2 z hz hl
  have hh' := hpow (L+1) (Nat.le_succ L)
  rw [pow_succ,pow_succ,hpow L le_rfl] at hh'
  have h0 : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ha).ne'
  exact hne (mul_left_cancel₀ (pow_ne_zero L h0) hh')

end
end Astra.Resolution
