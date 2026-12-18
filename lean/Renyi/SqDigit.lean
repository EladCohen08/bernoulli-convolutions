import Renyi.SqSmooth
import Many.Factors

/-! # A thinned digit difference as a finite probability law -/
open Real Finset
open scoped Classical
namespace Astra.Square
open Many (Alphabet)
noncomputable section

variable {α : Type} [Fintype α] {β u v : ℝ} {Q : ℕ}

def angle (Q : ℕ) := (2*π : ℝ) / Q
structure Period (β : ℝ) (Q : ℕ) : Prop where
  pos : 0 < Q
  small : angle Q ≤ (1-β⁻¹) * (1/8)

lemma period_exists (hb : 1 < β) : ∃ Q, Period β Q := by
  have hp : 0 < (1-β⁻¹)*(1/8) := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb))
    (by norm_num)
  obtain ⟨Q,hQ⟩ := exists_nat_gt (2*π/((1-β⁻¹)*(1/8)))
  have h0 : (0:ℝ) < Q := lt_trans (by positivity) hQ
  exact ⟨Q,by exact_mod_cast h0,(div_le_iff₀ h0).mpr (by linarith [(div_lt_iff₀ hp).mp hQ])⟩

lemma angle_pos (hq : 0 < Q) : 0 < angle Q := by unfold angle; positivity

variable (A : Alphabet α)
def single : Law α := ⟨A.p,fun i => (A.pos i).le,A.total⟩
def twin := (single A).prod (single A)
def phase (Q : ℕ) (x : α × α) := angle Q * (A.d x.1 - A.d x.2)
def pure (Q : ℕ) (t : ℝ) := ‖Many.factor A (t*angle Q)‖^2
def mixed (Q : ℕ) (u t : ℝ) := 1-u + u*pure A Q t
def penalty (Q : ℕ) (u t : ℝ) := -log (mixed A Q u t)

lemma pure_nonneg (Q : ℕ) (t : ℝ) : 0 ≤ pure A Q t := sq_nonneg _
lemma pure_le (Q : ℕ) (t : ℝ) : pure A Q t ≤ 1 := by
  simpa only [pure,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (Many.factor_bound A (t*angle Q)) 2

lemma pure_cos (Q : ℕ) (t : ℝ) : (twin A).trig (phase A Q) t = pure A Q t := by
  simp only [pure,Many.factor_sq,Law.trig,Law.E,twin,Law.prod,single,Fintype.sum_prod_type,
    phase,mul_assoc]

lemma twin_sym (Q : ℕ) : Sym (twin A) (phase A Q) := by
  intro f
  rw [twin,Law.prod_E,Law.prod_E,Law.swap]
  exact Law.cong _ fun i => Law.cong _ fun j => by simp [phase,← mul_neg,neg_sub]

lemma phase_le (hq : 0 < Q) (x : α × α) : |phase A Q x| ≤ angle Q := by
  rw [phase,abs_mul,abs_of_pos (angle_pos hq)]
  apply mul_le_of_le_one_right (angle_pos hq).le
  rw [abs_le]
  constructor <;> linarith [A.lo x.1,A.lo x.2,A.hi x.1,A.hi x.2]

def thin (hu : 0 < u) (hu1 : u ≤ 1) : Law (α × α) where
  w x := u*(twin A).w x + if x = (A.left,A.left) then 1-u else 0
  pos x := add_nonneg (mul_nonneg hu.le ((twin A).pos _)) (by split; linarith; exact le_rfl)
  total := by
    rw [sum_add_distrib,← mul_sum,(twin A).total]
    simp

lemma thin_E (hu : 0 < u) (hu1 : u ≤ 1) (f : α × α → ℝ) :
    (thin A hu hu1).E f = u * (twin A).E f + (1-u)*f (A.left,A.left) := by
  simp [Law.E,thin,add_mul,sum_add_distrib,mul_assoc,← mul_sum,ite_mul]

lemma thin_trig (Q : ℕ) (hu : 0 < u) (hu1 : u ≤ 1) (t : ℝ) :
    (thin A hu hu1).trig (phase A Q) t = mixed A Q u t := by
  rw [Law.trig,thin_E]
  change u * (twin A).trig (phase A Q) t + _ = _
  rw [pure_cos,mixed]
  simp [phase,add_comm]

lemma thin_sym (Q : ℕ) (hu : 0 < u) (hu1 : u ≤ 1) :
    Sym (thin A hu hu1) (phase A Q) := by
  intro f
  rw [thin_E,thin_E,twin_sym A Q f]
  simp [phase]

lemma mixed_floor (Q : ℕ) (hu : 0 < u) (t : ℝ) : 1-u ≤ mixed A Q u t :=
  le_add_of_nonneg_right (mul_nonneg hu.le (pure_nonneg ..))

lemma mixed_pos (Q : ℕ) (hu : 0 < u) (hu1 : u < 1) (t : ℝ) :
    0 < mixed A Q u t := (sub_pos.mpr hu1).trans_le (mixed_floor A Q hu t)

lemma mixed_dominates (Q : ℕ) (hu1 : u ≤ 1) (t : ℝ) : pure A Q t ≤ mixed A Q u t := by
  unfold mixed
  nlinarith [pure_le A Q t]

lemma mixed_one (Q : ℕ) (hu : 0 < u) (t : ℝ) : mixed A Q u t ≤ 1 := by
  unfold mixed
  nlinarith [pure_le A Q t]

lemma penalty_nn (Q : ℕ) (hu : 0 < u) (hu1 : u < 1) (x : ℝ) : 0 ≤ penalty A Q u x :=
  neg_nonneg.mpr (log_nonpos (mixed_pos A Q hu hu1 x).le (mixed_one A Q hu x))

lemma penalty_even (Q : ℕ) (u : ℝ) : Function.Even (penalty A Q u) := by
  intro x
  simp only [penalty,mixed,← pure_cos,Law.trig,neg_mul,cos_neg]

lemma penalty_zero (Q : ℕ) (u : ℝ) : penalty A Q u 0 = 0 := by
  simp only [penalty,mixed,← pure_cos,Law.trig,zero_mul,cos_zero,Law.const,mul_one,
    sub_add_cancel,log_one,neg_zero]

end
end Astra.Square
