import Renyi.SqInput
import Renyi.SqSummable

/-! # Closing the logarithmic energy argument at two thinning parameters -/
open Real Finset Filter Polynomial
open scoped Classical
namespace Astra.Square
open Many (Alphabet)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α)
    {β u v : ℝ} {Q : ℕ} {F : ℤ[X]} {k : ℝ → ℝ}

lemma Forced.diverges (h : Forced β k) (hk : Function.Even k) : Diverges β k := by
  intro U hU
  filter_upwards [h U hU] with n hn x hx hx'
  have he := hn |x| hx hx'
  rcases le_total 0 x with h0|h0
  · rwa [abs_of_nonneg h0] at he
  simp only [abs_of_nonpos h0,mul_neg,hk _] at he
  exact he

theorem amplify_subexp (hβ : Fourier.AlgBase β F) (hq : Period β Q)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) (hs : Subexp β (penalty A Q u)) :
    SummableShells β (penalty A Q v) := by
  have hb := hβ.one_lt
  have h0 := hβ.α_pos
  have hu1 := huv.trans hv
  have hv0 := hu.trans huv
  have hu' := penalty_regular A hb hq hu hu1
  have hv' := penalty_regular A hb hq hv0 hv
  have hw : 0 < 2*windowC := mul_pos (by norm_num) windowC_pos
  have hh := upper_of_subexp hb hu'.gentle hu'.pos (hu'.wide.local_sum h0) hw
    (penalty_slack A Q hu huv hv) hs
  obtain ⟨C,hc⟩ := penalty_controls A hq.pos hv0 hv
  obtain ⟨B,ht⟩ := penalty_tidy A hb hq hv0 hv
  obtain ⟨h1,h2⟩ := slack_range hu huv hv
  have hd : 0 < 3/(1-v)^2 := by have := sub_pos.mpr hv; positivity
  have hf' := (algebraic_forced hβ hc).diverges (penalty_even A Q _)
  have ba := barrier_of_upper hb hc hd hv'.zero (penalty_add A Q hv0 hv)
    (algebraic_windows hβ hc) h1 h2 hh ht hf'
  exact summable_shells hb ht (hv'.wide.local_sum h0) hw (penalty_even A Q _) ba

theorem amplify_fine (hβ : Fourier.AlgBase β F) (hq : Period β Q)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) (hf : Fine β (penalty A Q u)) :
    SummableShells β (penalty A Q v) :=
  amplify_subexp A hβ hq hu huv hv (subexp_of_fine
    (penalty_regular A hβ.one_lt hq hu (huv.trans hv)) (penalty_even A Q _)
    (penalty_reps A hβ.one_lt hq hu (huv.trans hv)) hf)

lemma pure_product_bound (Q : ℕ) (hu : 0 < u) (hu1 : u < 1) (β : ℝ) (n : ℕ) (t : ℝ) :
    (∏ i ∈ range n, pure A Q (β⁻¹^i*t)) ≤ score β (penalty A Q u) n t := by
  rw [score_prod A Q hu hu1]
  exact Finset.prod_le_prod₀ (fun i _ => pure_nonneg A Q _) (fun i _ => mixed_dominates A Q hu1.le _)

lemma pair_score (Q : ℕ) (hu : 0 < u) (hu1 : u < 1) (β : ℝ) (n : ℕ) (t : ℝ) :
    ((twin A).iid (Fin n)).trig (series β (phase A Q) n) t ≤
      score β (penalty A Q u) n t := by
  simp only [series_cos (twin_sym A Q),pure_cos]
  exact pure_product_bound A Q hu hu1 β n t

lemma true_pairs (hb : 1 < β) (Q : ℕ) (hu : 0 < u) (hu1 : u < 1) (n : ℕ) :
    β^n * ((twin A).iid (Fin n)).pr
      (fun x => β^n*|series β (phase A Q) n x| ≤ 1) ≤ 2 * mass β (penalty A Q u) n := by
  have h := Law.lower_gate ((twin A).iid (Fin n)) (one_le_pow₀ hb.le (n := n))
    (fun _ => zero_le_one) (fun i => score β (penalty A Q u) n i)
    (fun _ => (score_pos ..).le) (X := series β (phase A Q) n)
    (fun i => by simp only [Law.wave,one_mul]; exact pair_score A Q hu hu1 β n i)
  simpa only [one_mul,Law.pr,mass] using h

end
end Astra.Square
#print axioms Astra.Square.amplify_fine
