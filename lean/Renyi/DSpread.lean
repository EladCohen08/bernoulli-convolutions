import Renyi.DExpect

/-! # Exponential damping under a fixed number of independent translations -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter
variable {A η C δ a c : ℝ} {L : ℕ} {f : ℕ → ℤ → ℝ}

def Damped (f : ℕ → ℤ → ℝ) (b δ : ℝ) (m n : ℕ) :=
  ∀ {Ω S : Type} [Fintype Ω] [Fintype S] {P : Law Ω} {X : Ω → ℤ},
    Noise P X 2 δ n → ∀ (Q : Law S) (I : S → ℤ),
      (Q.prod (P.iid (Fin m))).E (fun w => f n (travel X I w)) ≤ exp (b*n)

lemma Tree.damp (h : Tree f (a+c) η C L) (hC : 0 < C) (hl : 0 < L)
    (ha : 0 ≤ a) (he : 0 < η) (hc : 0 < c) (hd : 0 < δ)
    (hδ : 4*c ≤ δ/4) (hs : 4*c ≤ η*(δ/16)) :
    ∃ r : ℕ, ∀ᶠ n in atTop, Damped f (a-2*c) δ (2^r) n := by
  let τ := (δ/8)^2
  have ht : 0 < τ := by unfold τ; positivity
  have hτ : √τ ≤ δ/8 := (sqrt_sq (by positivity : 0 ≤ δ/8)).le
  obtain ⟨K,hk,hm⟩ := mixing ht L
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (K / (δ/32)) (by norm_num : (1:ℝ) < 2)
  let m := Fintype.card (Fin (2^r))
  have h0 : 0 < (m:ℝ) := by simp only [m,Fintype.card_fin]; positivity
  have hK : K ≤ (m:ℝ)*(δ/32) := by
    simp only [m,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    exact ((div_lt_iff₀ (by positivity)).mp hr).le
  let B := 2*m*C + L*C^2
  have hb : 0 < B := by unfold B; positivity
  refine ⟨r,?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_slope (by positivity : 0 < δ/32) L,
    eventually_slope hc (log B)] with n hn hn' hu
  intro Ω S _ _ P X hp Q I
  rw [Law.prod_E]
  apply Law.le
  intro s
  refine (h.estimate P X hC.le hl (by positivity) he.le hδ hs hτ hn hn'.le hp hk hm h0 hK (I s)).trans ?_
  change B * exp _ ≤ _
  rw [← log_le_log_iff (mul_pos hb (exp_pos _)) (exp_pos _),log_mul hb.ne' (exp_pos _).ne',
    log_exp,log_exp]
  linarith

def powerSum (f : ℕ → ℤ → ℝ) (q : ℝ) (n : ℕ) := ∑ i ∈ bits n, (f n i)^q

lemma powerSum_nn (hf : ∀ n i, 0 ≤ f n i) (q : ℝ) (n : ℕ) : 0 ≤ powerSum f q n :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (hf ..) _

lemma powerSum_one_less {q : ℝ} {n : ℕ} (hq : 1 < q) (hf : ∀ n i, 0 ≤ f n i)
    (hlarge : log 2 ≤ q*c/2) (hp : exp ((a-c/2)*q*n) ≤ powerSum f q n) :
    powerSum f (q-1) n ≤ 2 * exp ((-a+c)*n) * powerSum f q n := by
  let b := exp ((a-c)*n)
  have hb : 0 < b := exp_pos _
  have he (i : ℤ) : f n i ^ (q-1) ≤ b^(q-1) + exp ((-a+c)*n)*f n i^q := by
    rcases le_total (f n i) b with hi|hi
    · exact le_add_of_le_of_nonneg (rpow_le_rpow (hf ..) hi (sub_nonneg.mpr hq.le))
        (mul_nonneg (exp_pos _).le (rpow_nonneg (hf ..) _))
    apply le_add_of_nonneg_of_le (by positivity)
    rw [power_step (hf n i) hq,← mul_assoc]
    refine le_mul_of_one_le_left (rpow_nonneg (hf ..) _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (exp_pos _).le)
    unfold b
    rw [← exp_add,one_le_exp_iff]
    linarith
  refine (sum_le_sum (s := bits n) fun i _ => he i).trans ?_
  rw [sum_add_distrib,sum_const,card_bits,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← exp_bits,← mul_sum]
  have ht : exp (log 2*n) * b^(q-1) ≤ exp ((-a+c)*n) * exp ((a-c/2)*q*n) := by
    rw [rpow_def_of_pos hb,show log b = _ from log_exp _,← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg n)]
  have hh := ht.trans (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  exact (add_le_add_left hh _).trans_eq (by unfold powerSum; ring)

end
end Astra.Dyad
