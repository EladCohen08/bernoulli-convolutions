import Astra.Extend

/-! # Accumulating independent fair bits

The blocks in Packed are ordered from right to left. Peel off the
rightmost one, apply induction to the earlier prefix, append this block
and finally append any unused letters to its right.
-/
namespace Astra.Information
noncomputable section
open Real Filter

variable {p lam a b s ε z : ℝ} {hp : 0 < p} {hp' : p < 1}

theorem prefix_zero (lam : ℝ) (hp : 0 < p) (hp' : p < 1) :
    prefixLaw hp hp' lam 0 = atom 0 := by
  ext f
  simp [prefixLaw, Tensor.Law.mean, Tensor.Law.wt, value, atom]

theorem Packed.weighted (hl : 0 < lam) (hz : 0 ≤ z) (hε : 0 ≤ ε)
    {n k : ℕ} (h : Packed lam p hp hp' n k a b s ε) :
    ∃ C ≤ (z+ε)^k, Weighted (Set.Icc (a*s) (b*s)) z (prefixLaw hp hp' lam n) C := by
  induction k generalizing n with
  | zero =>
    refine ⟨1,by simp,?_⟩
    have he : Weighted (Set.Icc (a*s) (b*s)) z (prefixLaw hp hp' lam 0) 1 :=
      by rw [prefix_zero]; exact .point _
    simpa only [zero_add] using he.append hp hp' lam n
  | succ k ih =>
    obtain ⟨j,l,hj,ho,hh⟩ := h
    have hpack : Packed lam p hp hp' (j 0) k a b s ε :=
      ⟨fun i => j i.succ,fun i => l i.succ,fun i =>
        ⟨(hj i.succ).1,ho 0 i.succ (Fin.succ_pos _)⟩,
        fun _ _ h => ho _ _ (Fin.succ_lt_succ_iff.mpr h),fun i => hh i.succ⟩
    obtain ⟨C,hC,hF⟩ := ih hpack
    obtain ⟨r,hr,hpair,hloss⟩ := hh 0
    obtain ⟨C',hC',hF'⟩ := hF.placed hp hp' lam hl hz r (fun x => (hr x).1) hloss hpair
    refine ⟨C',hC'.trans ?_,?_⟩
    · rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    have hx := hF'.append hp hp' lam (n - (j 0 + l 0))
    rwa [Nat.add_sub_of_le (hj 0).2] at hx

/-- The weight z is fixed before n. We ask for one quarter as many
    fair bits as there are blocks. -/
theorem moment_choice {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ z ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      (z+z) ^ ⌊c * log n⌋₊ ≤ (n:ℝ)^(-R) * z ^ ⌊(c/4) * log n⌋₊ := by
  let u := 4 * R / c + 4 * log 2
  have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
  have hu : 0 < u := by unfold u; positivity
  let z := exp (-u)
  have hz : 0 < z := exp_pos _
  have hze : log z = -u := log_exp _
  refine ⟨z, ⟨hz,exp_lt_one_iff.mpr (neg_neg_of_pos hu)⟩,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4/c)]
    with n hn ht
  have hn0 : (0:ℝ) < n := by positivity
  have hn1 := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have ht' : 4 ≤ c * log n := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ht
  let k := ⌊c * log n⌋₊
  let l := ⌊(c/4) * log n⌋₊
  have hk : 3/4 * (c * log n) ≤ k := by
    unfold k; linarith [Nat.lt_floor_add_one (c * log n)]
  have hl : (l:ℝ) ≤ (c/4) * log n := Nat.floor_le (by positivity)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
    show z + z = 2 * z by ring, log_mul (by norm_num) hz.ne',
    log_mul (by positivity) (by positivity), log_rpow hn0,log_pow,hze]
  have hu1 : 0 < u - log 2 := by
    unfold u
    linarith [div_pos (show 0 < 4 * R by positivity) hc]
  have he : u * c = 4 * R + 4 * log 2 * c := by unfold u; field_simp
  change (k:ℝ) * _ ≤ _ + (l:ℝ) * _
  linarith only [mul_le_mul_of_nonneg_right hk hu1.le, mul_le_mul_of_nonneg_right hl hu.le,
    congrArg (fun x : ℝ => x * log n) he, mul_nonneg (mul_pos hlog hc).le hn1,
    mul_nonneg hR.le hn1]

end
end Astra.Information
#print axioms Astra.Information.Packed.weighted
#print axioms Astra.Information.moment_choice
