import Astra.BlockScales

/-! # Placing a block in a geometric group

Count positions from the right end of the prefix. In the group between
r and B r, take C r letters. Move the start one digit at a time to
achieve the requested scale within a factor λ.
-/
open Real Filter
namespace Astra.Information
noncomputable section

theorem group_constants {χ γ D : ℝ} (hχ : 0 < χ) (hγ : χ < γ * log 2) :
    ∃ C B : ℕ, 0 < C ∧ 1 < B ∧
      χ + 2 ≤ (γ * log 2 - χ) * C ∧ D * log 2 * C ≤ χ * B := by
  obtain ⟨C,hC⟩ := exists_nat_gt ((χ + 2) / (γ * log 2 - χ))
  have hC0 : 0 < C := by
    have := lt_trans (div_pos (show 0 < χ + 2 by linarith) (sub_pos.mpr hγ)) hC
    exact_mod_cast this
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (D * log 2 * C / χ))
  rw [max_lt_iff] at hB
  exact ⟨C,B,hC0,by exact_mod_cast hB.1,
    by linarith [(div_lt_iff₀ (sub_pos.mpr hγ)).mp hC],
    by linarith [(div_lt_iff₀ hχ).mp hB.2]⟩

theorem find_offset {χ γ D δ : ℝ} {C B v r : ℕ}
    (hχ : 0 < χ) (hlo : χ + 2 ≤ (γ * log 2 - χ) * C)
    (hhi : D * log 2 * C ≤ χ * B)
    (hv : γ * ((C * r : ℕ) : ℝ) ≤ v) (hv' : (v:ℝ) ≤ D * ((C * r : ℕ) : ℝ))
    (hd : 0 ≤ δ) (hd' : δ ≤ 2 * r) :
    ∃ i : ℕ, r + C * r ≤ i ∧ i ≤ B * r ∧
      i * χ ≤ v * log 2 - δ ∧ v * log 2 - δ < (i + 1 : ℝ) * χ := by
  have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
  push_cast at hv hv'
  have h1 : ((r + C * r : ℕ) : ℝ) ≤ (v * log 2 - δ) / χ := by
    rw [le_div_iff₀ hχ]
    push_cast
    linarith only [hd',mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right hv hlog.le]
  have h2 : (v * log 2 - δ) / χ ≤ ((B * r : ℕ) : ℝ) := by
    rw [div_le_iff₀ hχ]
    push_cast
    linarith only [hd,mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right hv' hlog.le]
  have hf := Nat.floor_le (le_trans (Nat.cast_nonneg _) h1)
  exact ⟨_, Nat.le_floor h1, by exact_mod_cast hf.trans h2,
    (le_div_iff₀ hχ).mp hf, (div_lt_iff₀ hχ).mp (Nat.lt_floor_add_one _)⟩

theorem scale_match {lam s b : ℝ} (hl : 0 < lam) (hs : 0 < s) (hb : 0 < b)
    {i n v : ℕ} (hi : i ≤ n) (m : ℕ)
    (hlo : i * (-log lam) ≤ v * log 2 - (n * log lam - log (b*s)))
    (hhi : v * log 2 - (n * log lam - log (b*s)) < (i + 1 : ℝ) * (-log lam)) :
    lam * b / 2^m * s < lam^(n-i) * (1 / 2^(v+m)) ∧
      lam^(n-i) * (1 / 2^v) ≤ b * s := by
  have he (k : ℕ) : log (lam^(n-i) * (1 / 2^k)) =
      (n - i : ℝ) * log lam - k * log 2 := by
    rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_sub hi,
      one_div,log_inv, log_pow, ← sub_eq_add_neg]
  constructor
  · rw [← log_lt_log_iff (by positivity) (by positivity), he, Nat.cast_add,
      log_mul (by positivity) hs.ne', log_div (by positivity) (by positivity),
      log_mul hl.ne' hb.ne', log_pow]
    rw [log_mul hb.ne' hs.ne'] at hhi
    linarith
  · rw [← log_le_log_iff (by positivity) (by positivity), he]
    linarith

def Placed (lam p : ℝ) (hp : 0 < p) (hp' : p < 1) (l start : ℕ) (a b s ε : ℝ) : Prop :=
  ∃ r : (Fin l → Bool) → ℝ,
    (∀ x, 0 ≤ r x ∧ r x ≤ (coin l p hp hp').wt x) ∧
    Paired (fun x y => lam^start * |value l lam x - value l lam y| ∈ Set.Icc (a*s) (b*s))
      ((coin l p hp hp').wt - r) ∧ ∑ x, r x ≤ ε

theorem place_group {lam p : ℝ} (hl : 0 < lam) (hl' : lam < 1)
    {hp : 0 < p} {hp' : p < 1} {γ D ε b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    {C B r n m : ℕ} (hn : B * r ≤ n)
    (hlo : -log lam + 2 ≤ (γ * log 2 - -log lam) * C)
    (hhi : D * log 2 * C ≤ -log lam * B)
    (hδ : n * log lam - log (b*s) ∈ Set.Icc (0 : ℝ) (2 * r))
    (h : BlockPair lam p hp hp' (C*r) m γ D ε) :
    ∃ j, j + C * r ≤ n - r ∧ n - B * r ≤ j ∧
      Placed lam p hp hp' (C*r) j (lam*b/2^m) b s ε := by
  obtain ⟨v,hv,hv',w,hw,hpair,hloss⟩ := h
  obtain ⟨i,hi,hi',h1,h2⟩ := find_offset (neg_pos.mpr (log_neg hl hl')) hlo hhi
    hv hv' hδ.1 hδ.2
  have he := scale_match hl hs hb (hi'.trans hn) m h1 h2
  refine ⟨n-i, by omega, by omega,w,hw,hpair.mono ?_,hloss⟩
  intro x y hxy
  exact ⟨he.1.le.trans (mul_le_mul_of_nonneg_left hxy.1.le (by positivity)),
    (mul_le_mul_of_nonneg_left hxy.2.le (by positivity)).trans he.2⟩

end
end Astra.Information
#print axioms Astra.Information.place_group
