import Overlap.Entropy

/-! # Normalized finite digit systems
Letters carry independent positive weights. Distinct letters may even
have identical digit values. The distinguished endpoints 0 and 1 give
the real support interval and a uniform Fourier factor estimate. -/
open Finset Filter Real
open scoped Classical
namespace Astra.Many
open Information
open Overlap (observed observed_nonneg observed_congr)
noncomputable section

structure Alphabet (α : Type) [Fintype α] where
  p : α → ℝ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  d : α → ℝ
  lo : ∀ i, 0 ≤ d i
  hi : ∀ i, d i ≤ 1
  left : α
  right : α
  zero : d left = 0
  one : d right = 1

variable {α : Type} [Fintype α] (A : Alphabet α)

abbrev Word (α : Type) (n : ℕ) := Fin n → α

def letters (n : ℕ) : Tensor.Law (Fin n) α where
  p _ := A.p
  nonneg _ i := (A.pos i).le
  total _ := A.total

def term (n : ℕ) (lam : ℝ) (i : Fin n) (b : α) := lam^(i:ℕ) * A.d b
def val (n : ℕ) (lam : ℝ) (x : Word α n) := ∑ i, term A n lam i (x i)
def prefixTest (lam : ℝ) (n : ℕ) : TestLaw :=
  fun f => (letters A n).mean (fun x => f (val A n lam x))

lemma positive (n : ℕ) (x : Word α n) : 0 < (letters A n).wt x :=
  prod_pos fun i _ => A.pos (x i)

def entropy (lam : ℝ) (n : ℕ) := observed (letters A n).wt (val A n lam)
def rate (lam : ℝ) := ⨅ n : ℕ, entropy A lam (n+1) / ((n:ℝ)+1)

lemma entropy_nonneg (lam : ℝ) (n : ℕ) : 0 ≤ entropy A lam n :=
  observed_nonneg _ (positive A n) (letters A n).mass_one

theorem rate_le (lam : ℝ) (n : ℕ) :
    n * rate A lam ≤ entropy A lam n := by
  cases n with
  | zero => simpa using entropy_nonneg A lam 0
  | succ n =>
    rw [Nat.cast_succ, mul_comm, ← le_div_iff₀ (by positivity)]
    exact ciInf_le (f := fun j : ℕ => entropy A lam (j+1) / ((j:ℝ)+1))
      ⟨0,by rintro _ ⟨j,rfl⟩; exact div_nonneg (entropy_nonneg ..) (by positivity)⟩ n

/-- Surplus at a finite resolution suffices. There is no requirement
that individual words or even different values be resolved. -/
def Fine (lam : ℝ) (H : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, C * n ≤ (t:ℝ) * log 2 →
    n * H ≤ observed (letters A n).wt (realCell (term A n lam) t)

def Separated (lam : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ x y : Word α n, val A n lam x ≠ val A n lam y →
    exp (-C * n) ≤ |val A n lam x - val A n lam y|

theorem fine_of_separated {lam : ℝ} (h : Separated A lam) :
    Fine A lam (rate A lam) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, Eventually.of_forall fun n t ht => (rate_le A lam n).trans_eq ?_⟩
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
end Astra.Many
#print axioms Astra.Many.fine_of_separated
