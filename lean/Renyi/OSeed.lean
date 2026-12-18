import Renyi.OBatch

/-! # Normalized integer noise and independent starting points -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω ι S : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype S]
variable {P : Law Ω} (Q : Law S) {Z : Ω → ℤ} {R t θ δ : ℝ} {n l k : ℕ}
    {c : ℕ → Ω → ℤ}

structure Noise (P : Law Ω) (Z : Ω → ℤ) (R δ : ℝ) (n : ℕ) : Prop where
  full : P.Full
  width : ∀ x, |(Z x:ℝ)| ≤ R^n
  atom : ∀ v, hist P Z v ≤ exp (-δ*n)

lemma Noise.bound (h : Noise P Z R δ n) (hr : 0 < R) (x : Ω) :
    |normalized R n Z x| ≤ 1 := by
  rw [normalized,abs_div,abs_of_pos (pow_pos hr _),div_le_one (by positivity)]
  exact h.width x

lemma Noise.finest (h : Noise P Z R δ n) (hr : 0 < R)
    (hc : Tiles R (normalized R n Z) c) (x : Ω) : P.cell (c n) x ≤ 7*exp (-δ*n) := by
  let s := Icc (c n x - 3) (c n x + 3)
  have he (y) : flag (c n y = c n x) ≤ ∑ i ∈ s, flag (Z y = i) := by
    by_cases hy : c n y = c n x
    · have ht := hc.close n y
      rw [normalized,mul_div_cancel₀ _ (by positivity),hy,abs_le] at ht
      have hi : Z y ∈ s := by
        rw [mem_Icc]
        constructor
        · exact_mod_cast (show (c n x:ℝ) - 3 ≤ Z y by linarith)
        exact_mod_cast (show (Z y:ℝ) ≤ c n x + 3 by linarith)
      refine le_trans ?_ (single_le_sum (f := fun i => flag (Z y = i)) (fun _ _ => flag_nonneg _) hi)
      simp [hy]
    rw [flag_false hy]; exact sum_nonneg fun _ _ => flag_nonneg _
  rw [P.cell_eq]
  refine (P.mono he).trans ?_
  rw [P.sumE]
  refine (sum_le_card_nsmul s _ _ (fun i _ => h.atom i)).trans_eq ?_
  have hh : s.card = 7 := by unfold s; rw [Int.card_Icc]; omega
  rw [hh,nsmul_eq_mul]; norm_num

def travel (Z : Ω → ℤ) (I : S → ℤ) (w : S × (ι → Ω)) := shifted Z (I w.1) w.2

def avoid (Z : Ω → ℤ) (P : Law Ω) (R θ : ℝ) (c : ℕ → Ω → ℤ) (n : ℕ)
    (w : S × (ι → Ω)) :=
  ∑ i, flag (drift P R (normalized R n Z) c n (w.2 i) < 2*θ*n)

omit [DecidableEq ι] [Fintype S] in
lemma avoid_nn (Z : Ω → ℤ) (P : Law Ω) (R θ : ℝ) (c : ℕ → Ω → ℤ) (n : ℕ)
    (w : S × (ι → Ω)) : 0 ≤ avoid Z P R θ c n w :=
  sum_nonneg fun _ _ => flag_nonneg _

lemma avoidance (h : Noise P Z R δ n) (hr : 1 < R) (hn : 0 < n)
    (hc : Tiles R (normalized R n Z) c) (he : economical δ) (ht : 2*θ = δ/(8*heat R)) :
    (Q.prod (P.iid ι)).E (avoid Z P R θ c n) ≤ (Fintype.card ι:ℝ) * exp (-(δ/8)*n) := by
  have hp : 0 < R := by linarith
  have ha := drift_low P h.full hr hc (h.bound hp) hn he (h.finest hp hc)
  rw [Law.prod_E]
  apply Q.le
  intro y
  unfold avoid
  rw [Law.sumE]
  have hh (i : ι) : (P.iid ι).E (fun w => flag
      (drift P R (normalized R n Z) c n (w i) < 2*θ*n)) ≤ exp (-(δ/8)*n) := by
    rw [ht,P.marginal i (fun x => flag (drift P R (normalized R n Z) c n x < δ/(8*heat R)*n))]
    exact ha
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => hh i

end
end Astra.Orders
