import Renyi.FLimits

/-! # Choosing the test, mask density and window length -/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet)
noncomputable section

lemma tiny_three {a b c : ℝ} (h1 : 0 < a) (h2 : 0 < b) (h3 : 0 < c) (X Y Z : ℝ) :
    ∃ t : ℝ, 0 < t ∧ X*t ≤ a ∧ Y*t ≤ b ∧ Z*t ≤ c := by
  obtain ⟨t,ht,he⟩ := tiny (max X (max Y Z)) (lt_min h1 (lt_min h2 h3))
  rw [max_mul_of_nonneg _ _ ht.le,max_mul_of_nonneg _ _ ht.le] at he
  exact ⟨t,ht,le_trans (le_max_left ..) (he.trans (min_le_left ..)),
    le_trans ((le_max_left ..).trans (le_max_right ..))
      (he.trans ((min_le_right ..).trans (min_le_left ..))),
    le_trans ((le_max_right ..).trans (le_max_right ..))
      (he.trans ((min_le_right ..).trans (min_le_right ..)))⟩

variable {α : Type} [Fintype α] {A : Alphabet α} {β δ ζ q a u D κ g : ℝ}
  {S : Test A β δ} {M n r : ℕ}

lemma choose_shift (hD : 0 < D) (hd : 0 < δ) (χ H : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/2 ∧ κ*χ ≤ δ/4 ∧ κ*H ≤ D := by
  obtain ⟨κ,hκ,h1,h2,h3⟩ := tiny_three (by norm_num : (0:ℝ) < 1/2)
    (by positivity : 0 < δ/4) hD 1 χ H
  exact ⟨κ,hκ,by simpa using h1,by rw [mul_comm]; exact h2,by rw [mul_comm]; exact h3⟩

lemma choose_mask (S : Test A β δ) (hg : 0 < g) (hκ : 0 < κ) :
    ∃ u ζ : ℝ, 0 ≤ u ∧ 16*exp (-u) ≤ g ∧ 0 < ζ ∧
      8*u*ζ ≤ g ∧ 8*S.cap*ζ ≤ S.T.ε*κ ∧ 16*ζ ≤ S.T.ε := by
  obtain ⟨U,hU,h'⟩ := large 16 hg
  have hu : 0 < (U:ℝ) := by positivity
  have he : 16*exp (-(U:ℝ)) ≤ g := by
    rw [exp_neg,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num) hu (by linarith [add_one_le_exp U])).trans h'
  have hp := S.T.hpε
  obtain ⟨ζ,hz,h1,h2,h3⟩ := tiny_three hg (mul_pos hp hκ) hp (8*U) (8*S.cap) 16
  exact ⟨U,ζ,hu.le,he,hz,h1,h2,h3⟩

lemma window_for (S : Test A β δ) (hd : 0 < δ) (hM : 0 < M)
    (hM' : log 41 ≤ δ/4*M) (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hχ : κ*log β ≤ δ/4)
    (hz : 8*S.cap*ζ ≤ S.T.ε*κ) (hz' : 16*ζ ≤ S.T.ε) :
    ∃ n r J : ℕ, Window S n r M J ∧ (r:ℝ) ≤ κ*M ∧
      8*S.cap*ζ*M ≤ S.T.ε*(r+1) ∧ 8*ζ*M ≤ S.T.ε*n := by
  let r := ⌊κ*M⌋₊
  have hR : (r:ℝ) ≤ κ*M := Nat.floor_le (by positivity)
  have hr : 2*(r:ℝ) ≤ M := by
    linarith only [hR,mul_le_mul_of_nonneg_right hκ' (Nat.cast_nonneg (α := ℝ) M)]
  have hr' : 2*r ≤ M := by exact_mod_cast hr
  let n := M-r
  have hn : 0 < n := by unfold n; omega
  have hs : n+r = M := by unfold n; omega
  have he : (n:ℝ)+r = M := by exact_mod_cast hs
  obtain ⟨J,hJ,hrJ⟩ := ((eventually_ge_atTop M).and
    (eventually_resolved S.hb (block A β n))).exists
  have ht : (M:ℝ) ≤ 2*n := by linarith
  refine ⟨n,r,J,⟨hn,hs,hJ,hrJ,?_⟩,hR,?_,?_⟩
  · rw [show M-n = r by omega]
    linarith only [hM',mul_le_mul_of_nonneg_left ht hd.le,
      mul_le_mul_of_nonneg_right hχ (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_right hR (log_pos S.hb).le]
  · have ht' : κ*M ≤ (r:ℝ)+1 := (Nat.lt_floor_add_one _).le
    exact (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht' S.T.hpε.le)
  linarith only [mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left ht S.T.hpε.le]

end
end Astra.Free
