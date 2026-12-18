import Astra.DensityResult

/-! # Entropy of values, allowing collisions
All logarithms are natural. The infimum is over strictly positive lengths.
The sample point is a word, but its information is computed from the entire
fiber of the sum map. -/
open Finset Real Filter
open scoped Classical
namespace Astra.Overlap
open Information
noncomputable section

def observed {Ω B : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → B) : ℝ :=
  ∑ x, w x * -log (mass w f x)

theorem observed_congr {Ω B C : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → B) (g : Ω → C)
    (h : ∀ x y, f x = f y ↔ g x = g y) : observed w f = observed w g := by
  simp only [observed, mass, h]

theorem observed_nonneg {Ω B : Type*} [Fintype Ω] {w : Ω → ℝ} (f : Ω → B)
    (hp : ∀ x, 0 < w x) (ht : ∑ x, w x = 1) : 0 ≤ observed w f := by
  refine sum_nonneg fun x _ => mul_nonneg (hp x).le (neg_nonneg.mpr ?_)
  have hb : mass w f x ≤ 1 := by
    rw [← ht]
    refine sum_le_sum fun y _ => ?_
    split <;> simp [(hp y).le]
  exact log_nonpos (mass_pos hp f x).le hb

variable {p : ℝ} (hp : 0 < p) (hu : p < 1)
def entropy (lam : ℝ) (n : ℕ) := observed (coin n p hp hu).wt (value n lam)

def rate (lam : ℝ) := ⨅ n : ℕ, entropy hp hu lam (n+1) / ((n:ℝ)+1)

lemma entropy_nonneg (lam : ℝ) (n : ℕ) : 0 ≤ entropy hp hu lam n := by
  apply observed_nonneg _ _ (coin n p hp hu).mass_one
  intro x
  exact prod_pos fun i _ => by simp only [coin]; split <;> linarith

theorem rate_le (lam : ℝ) (n : ℕ) :
    n * rate hp hu lam ≤ entropy hp hu lam n := by
  cases n with
  | zero => simpa using entropy_nonneg hp hu lam 0
  | succ n =>
    rw [Nat.cast_succ, mul_comm, ← le_div_iff₀ (by positivity)]
    exact ciInf_le (f := fun j : ℕ => entropy hp hu lam (j+1) / ((j:ℝ)+1))
      ⟨0,by rintro _ ⟨j,rfl⟩; exact div_nonneg (entropy_nonneg ..) (by positivity)⟩ n

/-- Surplus at a finite resolution suffices. There is no requirement
that individual words or even different values be resolved. -/
def Fine (lam : ℝ) (H : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, C * n ≤ (t:ℝ) * log 2 →
    n * H ≤ observed (coin n p hp hu).wt (realCell (digits n lam) t)

def Separated (lam : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ x y : Fin n → Bool, value n lam x ≠ value n lam y →
    exp (-C * n) ≤ |value n lam x - value n lam y|

theorem fine_of_separated {lam : ℝ} (h : Separated lam) :
    Fine hp hu lam (rate hp hu lam) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, Eventually.of_forall fun n t ht => (rate_le hp hu lam n).trans_eq ?_⟩
  apply observed_congr
  intro x y
  constructor
  · intro he
    exact congrArg (fun v : ℝ => ⌊(2:ℝ)^t * v⌋) he
  · intro he
    by_contra hxy
    refine (same_cell he).not_ge (le_trans ?_ (hC n x y hxy))
    rw [neg_mul,exp_neg,one_div,inv_le_inv₀ (by positivity) (exp_pos _),
      ← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
    exact ht

end
end Astra.Overlap
#print axioms Astra.Overlap.fine_of_separated
