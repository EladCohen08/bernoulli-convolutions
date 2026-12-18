import Renyi.SqSumCost

/-! # Finite mixtures, with an independent uniform shift -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {Ω A Γ : Type} [Fintype Ω] [Fintype Γ] {m : ℕ}

namespace Law

def prod (P : Law Ω) (Q : Law Γ) : Law (Ω × Γ) where
  w x := P.w x.1 * Q.w x.2
  pos x := mul_nonneg (P.pos _) (Q.pos _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,P.total,Q.total]

variable (P : Law Ω) (Q : Law Γ)
lemma prod_full (hp : P.Full) (hq : Q.Full) : (P.prod Q).Full :=
  fun _ => mul_pos (hp _) (hq _)
lemma prod_E (f : Ω × Γ → ℝ) :
    (P.prod Q).E f = P.E (fun x => Q.E (fun y => f (x,y))) := by
  simp only [E,prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

lemma prod_cell (c : Ω × Γ → A) (x : Ω) (y : Γ) :
    (P.prod Q).cell (pair Prod.fst c) (x,y) =
      P.w x * Q.cell (fun z => c (x,z)) y := by
  simp only [cell,Information.mass,prod,Fintype.sum_prod_type,pair,Prod.mk.injEq]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [mul_sum,mul_ite]
  intro z _ hz
  simp [hz]

lemma prod_first (x : Ω) (y : Γ) :
    (P.prod Q).cell Prod.fst (x,y) = P.w x := by
  simp [cell,Information.mass,prod,Fintype.sum_prod_type,← mul_sum,Q.total]

lemma prod_H (hp : P.Full) (hq : Q.Full) (c : Ω × Γ → A) :
    P.E (fun x => Q.H (fun y => c (x,y))) ≤ (P.prod Q).H c := by
  apply le_trans _ ((P.prod Q).CI_le_H (P.prod_full Q hp hq) Prod.fst c)
  rw [CI,prod_E]
  exact le_of_eq <| P.cong fun x => Q.cong fun y => by
    rw [inc,prob,chance,prod_cell,prod_first,mul_div_cancel_left₀ _ (hp x).ne',info]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  pos _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

lemma uniform_full [Nonempty Ω] : (uniform Ω).Full := fun _ =>
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
lemma uniform_fin [NeZero m] (f : ℕ → ℝ) :
    (uniform (Fin m)).E (fun i => f i) = (∑ i ∈ range m, f i) / m := by
  unfold E uniform
  simp only [Fintype.card_fin]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range,div_eq_inv_mul]

end Law

def roll (β : ℝ) (X : Ω → ℝ) (x : Fin m × Ω) := β⁻¹^x.1.val * X x.2

lemma roll_sym (β : ℝ) {P : Law Ω} {X : Ω → ℝ} (hs : Sym P X)
    (Q : Law (Fin m)) : Sym (Q.prod P) (roll β X) := by
  intro f
  rw [Law.prod_E,Law.prod_E]
  exact Q.cong fun y => (hs.scale (β⁻¹^y.val)) f

omit [Fintype Ω] in
lemma roll_small {β : ℝ} (hb : 1 < β) {X : Ω → ℝ} (hx : ∀ x, |X x| ≤ 1)
    (x : Fin m × Ω) : |roll β X x| ≤ 1 := by
  have h0 : 0 < β := by linarith
  rw [roll,abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^x.1.val)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
    (by positivity) (inv_lt_one_of_one_lt₀ hb).le)).trans (hx _)

omit [Fintype Ω] in
lemma step_roll {β : ℝ} (hb : 1 < β) (X : Ω → ℝ) (n : ℕ) (i : Fin m) (x : Ω) :
    steps β (roll β X) n (i,x) =
      if i.val ≤ n then steps β X (n-i.val) x else β⁻¹^(i.val-n) * X x := by
  have h0 : 0 < β := by linarith
  unfold steps roll
  simp only [inv_pow,← mul_assoc]
  split
  · rw [pow_sub₀ _ h0.ne' (by assumption)]
  · rw [pow_sub₀ _ h0.ne' (by omega),mul_inv_rev,inv_inv]

def profile (P : Law Ω) (k : ℝ → ℝ) (β : ℝ) (X : Ω → ℝ) (n : ℕ) :=
  W P (costs k β X) (n+1)
def marginalH (P : Law Ω) (β : ℝ) (X : Ω → ℝ) (n : ℕ) :=
  P.H (fun x => ⌊steps β X n x⌋)

lemma roll_entropy {β : ℝ} (hb : 1 < β) {P : Law Ω} (hp : P.Full) (X : Ω → ℝ)
    [NeZero m] {n : ℕ} (hm : m ≤ n) :
    (Law.uniform (Fin m)).E (fun i => marginalH P β X (n-i.val)) ≤
      marginalH ((Law.uniform (Fin m)).prod P) β (roll β X) n := by
  refine le_trans ?_ (Law.prod_H _ _ Law.uniform_full hp _)
  apply Law.mono
  intro i
  unfold marginalH
  apply le_of_eq
  congr 1
  funext x
  rw [step_roll hb,ite_eq_left (i.isLt.le.trans hm)]

end
end Astra.Square
