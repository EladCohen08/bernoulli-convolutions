import Renyi.GDiscount

/-! # Finite-scale entropy gain from a convolution power -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {q δ g χ U : ℝ} {n r : ℕ}
    {P : Law Ω} {X : Ω → ℤ} {Q : Law Γ} {Y : Γ → ℤ}

lemma improved (hq : 1 < q) (hu : 0 < U) (hk : 4*g ≤ δ) (hl : 4*g ≤ (q-1)*(δ/2))
    (hn : log 2 ≤ g*n) (hp : Peak P X (2^r) (exp (-(χ+2*δ)*n)))
    (ht : exp (-((q-1)*(χ+δ/2))*n) ≤ en Q Y q) :
    Budget q (blur P X (hist Q Y)) (en Q Y q * tariff q U (g/2^r*n)) := by
  intro s
  let f := hist Q Y
  have hb : ∑ i ∈ s, P.E (fun x => f (i-X x)^q) ≤ en Q Y q := by
    rw [← P.sumE]
    apply P.le
    intro x
    exact (en_budget Q Y (by linarith : 0 < q)).reindex
      (c := fun i => i-X x) (fun _ _ e => sub_left_inj.mp e) s
  have ht := blurred hq hk hl hn hp ht s
  have he (i) : (blur P X f i)^q ≤ (4/U^(q-1))*P.E (fun x => f (i-X x)^q) +
      (4*U*mid q)^2 * (blur P X (radicand Q Y q) i)^2 :=
    interpolate P hq hu (f := fun x => f (i-X x)) (fun _ => hist_nn ..)
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _))).trans_eq ?_
  rw [tariff,neg_mul]; ring

/-- The original observation need only have an upper bound on its moment.
It can already be spread out on a much finer grid. -/
def Gain (q χ δ ε : ℝ) (r n : ℕ) :=
  ∀ {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (P : Law Ω) (X : Ω → ℤ) (Q : Law Γ) (Y : Γ → ℤ),
    Peak P X (2^r) (exp (-(χ+2*δ)*n)) →
    en Q Y q ≤ exp (-((q-1)*χ-ε)*n) →
    Budget q (blur P X (hist Q Y)) (exp (-((q-1)*χ+ε)*n))

theorem gain (hq : 1 < q) (hd : 0 < δ) (χ : ℝ) (r : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, Gain q χ δ ε r n := by
  let g := min (δ/4) ((q-1)*δ/8)
  have h1 : 4*g ≤ δ := by linarith only [show g ≤ δ/4 from min_le_left ..]
  have h2 : 4*g ≤ (q-1)*(δ/2) := by
    linarith only [show g ≤ (q-1)*δ/8 from min_le_right ..]
  have hg : 0 < g := lt_min (by positivity) (by have := sub_pos.mpr hq; positivity)
  obtain ⟨c,hc,h⟩ := cheap hq (show 0 < g/2^r by positivity)
  let ε := min g (c/2)
  have he : 0 < ε := lt_min hg (by positivity)
  have he1 : ε ≤ g := min_le_left ..
  have he2 : ε ≤ c/2 := min_le_right ..
  refine ⟨ε,he,?_⟩
  filter_upwards [h,eventually_slope hg (log 2)] with n hn hn'
  intro Ω Γ _ _ P X Q Y hp hy
  rcases le_total (exp (-((q-1)*(χ+δ/2))*n)) (en Q Y q) with ht|ht
  · refine (improved hq (exp_pos _) h1 h2 hn'.le hp ht).weaken
      ((mul_le_mul_of_nonneg_left hn (en_pos Q Y q).le).trans
      ((mul_le_mul_of_nonneg_right hy (exp_pos _).le).trans ?_))
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right he2 (Nat.cast_nonneg (α := ℝ) n)]
  refine ((en_budget Q Y (by linarith : 0 < q)).blur_bound hq (hist_nn _ _) P X).weaken
    (ht.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
  linarith

end
end Astra.Resolution
#print axioms Astra.Resolution.gain
