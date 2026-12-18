import Renyi.SqMain

/-! # Realizing the sampled Fourier weights with independent blocks -/
open Real Finset Function
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {P : Law Ω} {X : Ω → ℝ}
    {β : ℝ} {k : ℝ → ℝ} {n : ℕ}

lemma Sym.sum (hs : Sym P X) (a : ι → ℝ) (s : Finset ι) :
    Sym (P.iid ι) (fun w => ∑ i ∈ s, a i * X (w i)) := by
  induction s using Finset.induction_on with
  | empty => intro f; simp
  | @insert i s hi ih =>
    intro f
    let g (w : ι → Ω) := ∑ j ∈ s, a j * X (w j)
    have he (w : ι → Ω) (y : Ω) :
        ∑ j ∈ insert i s, a j * X (update w i y j) = g w + a i * X y := by
      rw [sum_insert hi,update_self,add_comm]
      exact congrArg (· + a i * X y) (sum_congr rfl fun j hj => by
        rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])
    rw [← P.resample i,← P.resample i (fun w => f (∑ j ∈ insert i s, a j * X (w j)))]
    simp only [he,neg_add]
    apply Eq.trans _ (ih (fun t => P.E (fun y => f (t+a i*X y))))
    exact Law.cong _ fun w => by simpa only [mul_neg] using hs (fun t => f (-g w+a i*t))

lemma Sym.series (hs : Sym P X) (β : ℝ) (n : ℕ) :
    Sym (P.iid (Fin n)) (Astra.Square.series β X n) :=
  hs.sum (fun i : Fin n => β⁻¹^i.val) univ

lemma score_blocks (β : ℝ) (k : ℝ → ℝ) (n T : ℕ) (t : ℝ) :
    (∏ i ∈ range T, score β k n ((β^n)⁻¹^i*t)) = score β k (n*T) t := by
  induction T with
  | zero => simp [score,charge]
  | succ T ih =>
    rw [prod_range_succ,ih,Nat.mul_succ,score_split,← inv_pow,← pow_mul]

lemma blocks_realize (hx : Realizes β k n P X) (hs : Sym P X)
    (hb : 64 ≤ β^n) (hu : ∀ x, |X x| ≤ 1/512) (T : ℕ) :
    Realizes β k (n*T) (P.iid (Fin T)) (series (β^n) X T) := by
  have h0 : 0 < β^n := by linarith
  have h1 : 1 < β^n := by linarith
  have h2 : (β^n)⁻¹ ≤ 1/2 := by rw [inv_le_iff_one_le_mul₀ h0]; linarith
  refine ⟨fun x => ?_,fun t => ?_,series_sin hs _ _⟩
  · exact (le_add_of_nonneg_right (by positivity : 0 ≤ (β^n)⁻¹^T*(1/8))).trans
      (series_range h1 (fun y => (hu y).trans (by linarith)) T x)
  rw [← score_blocks]
  exact (series_cos hs (β^n) T t).trans (prod_congr rfl (fun i _ => hx.real _))

end
end Astra.Square
