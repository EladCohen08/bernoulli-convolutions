import Renyi.DCoef
import Renyi.DUsage

/-! # Uniformity modulo a fixed power of two after independent resampling -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  (P : Law Ω) (X : Ω → ℤ) {L : ℕ} {U τ : ℝ}

lemma inversion_le (h : ∀ k ∈ range (2^L), k ≠ 0 → ‖coef P X L k‖ ≤ U)
    (hu : 0 ≤ U) (r : ℤ) :
    2^L * P.pr (fun x => low L (X x) = low L r) ≤ 1 + 2^L * U := by
  rw [Law.pr,← P.mul]
  simp_rw [← orthogonal]
  rw [P.sumE]
  have hb (k : ℕ) : P.E (fun x => (chi L k (X x-r)).re) ≤ ‖coef P X L k‖ := by
    have he : P.E (fun x => (chi L k (X x-r)).re) =
        (coef P X L k * chi L k (-r)).re := by
      simp only [coef,sum_mul,Complex.re_sum,Law.E,mul_assoc,← chi_add,sub_eq_add_neg]
      simp
    rw [he]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,chi_norm,mul_one])
  have ht : ∑ k ∈ range (2^L), (flag (k = 0) + U) = 1 + 2^L * U := by
    rw [sum_add_distrib,sum_eq_single_of_mem 0 (mem_range.mpr (by positivity))]
    · simp
    exact fun k _ hk => flag_false hk
  refine le_trans ?_ ht.le
  apply sum_le_sum
  intro k hk
  refine (hb k).trans ?_
  by_cases e : k = 0
  · rw [flag_true e]; exact (coef_le ..).trans (le_add_of_nonneg_right hu)
  rw [flag_false e,zero_add]
  exact h k hk e

omit [DecidableEq ι] in
lemma chi_sum (L k : ℕ) (f : ι → ℤ) :
    chi L k (∑ i, f i) = ∏ i, chi L k (f i) := by
  suffices h : ∀ s : Finset ι, chi L k (∑ i ∈ s, f i) = ∏ i ∈ s, chi L k (f i) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,chi_add,ih]

lemma coef_sum (P : ι → Law Ω) (L k : ℕ) :
    coef (bundle P) (fun x => ∑ i, X (x i)) L k = ∏ i, coef (P i) X L k := by
  unfold coef
  rw [Fintype.prod_sum (κ := fun _ : ι => Ω) (fun i y => ((P i).w y:ℂ)*chi L k (X y))]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,chi_sum,← Complex.ofReal_prod]
  rfl

variable (ι) in
def seenAt (j : ℕ) (x : ι → Ω) := fun i => prefixAt X j (x i)
def turns (τ : ℝ) (j : ℕ) (x : ι → Ω) := ∑ i, live P X τ j (x i)
def after (j : ℕ) (x : ι → Ω) := ∑ i, tail j (X (x i))

theorem mixing (ht : 0 < τ) (L : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (P : Law Ω) (X : Ω → ℤ), P.Full → ∀ j (x : ι → Ω), K ≤ turns P X τ j x →
      ∀ r : ℤ, ((P.iid ι).given (seenAt ι X j) x).pr
        (fun y => low L (after X j y) = low L r) ≤ 2 / 2^L := by
  obtain ⟨g,hg,he⟩ := uniform_gap L
  let c := g*τ^2/2
  have hc : 0 < c := by unfold c; positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 * L / c,by positivity,?_⟩
  intro Ω ι _ _ _ P X hp j x hx r
  have hk (k : ℕ) (h : k ∈ range (2^L)) (h0 : k ≠ 0) :
      ‖coef ((P.iid ι).given (seenAt ι X j) x) (after X j) L k‖ ≤ exp (-(log 2 * L)) := by
    unfold seenAt after
    rw [P.iid_given hp,coef_sum (fun y => tail j (X y)),norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => coef_exp P X ht hg (he k h h0) j (x i))).trans ?_
    rw [← Real.exp_sum,← mul_sum,exp_le_exp]
    have hm := (div_le_iff₀ hc).mp hx
    change -c * turns P X τ j x ≤ _
    linarith
  have hm := inversion_le _ _ hk (exp_pos _).le r
  rw [exp_neg,exp_bits,mul_inv_cancel₀ (by positivity),one_add_one_eq_two] at hm
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hm

end
end Astra.Dyad
