import Renyi.FProfile

/-! # A uniform dispersion test on words -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
open Orders (block)
noncomputable section
variable {α Γ : Type} [Fintype α] {A : Alphabet α} {n m M J : ℕ} {β δ : ℝ}

structure Test (A : Alphabet α) (β δ : ℝ) where
  hb : 1 < β
  m : ℕ
  pos : 0 < m
  many : (Fintype.card α:ℝ)*log (m+1:ℝ) ≤ m*δ
  T : Plan β (logBudget A) m δ

lemma test_exists (A : Alphabet α) (hb : 1 < β) (hd : 0 < δ) :
    Nonempty (Test A β δ) := by
  obtain ⟨m,hm,hm'⟩ := many_copies (Fintype.card α) hd
  obtain ⟨t⟩ := plan_exists hb (logBudget_nn A) m hd
  exact ⟨hb,m,hm,hm',t⟩

namespace Test
variable (S : Test A β δ)

def mark (g : Bool) (j : ℕ) (x : Word α n) :=
  active (wordLaw A n) β (block A β n) S.T.L S.T.ξ g j x
def occ (j : ℕ) (x : Word α n) := ∃ g, S.mark g j x
def cap := allowance (logBudget A) S.T.l S.T.L + 1

lemma cap_pos : 0 < S.cap := by
  unfold cap allowance
  have := logBudget_nn A
  have := loss_pos S.T.hpL
  positivity

lemma occ_bound (x : Word α n) (M J : ℕ) :
    ∑ j ∈ Ico M J, flag (S.occ j x) ≤ S.cap*n := by
  have h := active_tally (X := block A β n) (full_word A n) S.hb S.T.hpL
    S.T.depth' x M J (word_surprise A x)
  refine h.trans ?_
  unfold cap allowance
  rw [add_mul,one_mul]
  exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

variable [Fintype Γ] {R : Law Γ}

lemma check (hr : R.Full) (f : Γ → Word α n)
    (hn : n ≤ M) (hm : M ≤ J) (hJ : Resolved β (block A β n) J)
    (hgap : log 41 + (M-n:ℕ)*log β ≤ δ*n)
    (hs : ∑ j ∈ Ico M J, (R.pr (fun y => S.occ j (f y)))^2 ≤ S.T.ε*n) :
    R.CI (Orders.bin A β n ∘ f) (block A β n ∘ f) ≤ 3*δ*n := by
  have h1 := S.T.control (f := f) (full_word A n) hr S.hb hn hm hJ (word_surprise A) hs
  have h2 := total_entropy A hr β f S.m
  have hm' : 0 < (S.m:ℝ) := by exact_mod_cast S.pos
  apply le_of_mul_le_mul_left _ hm'
  change S.m * R.CI (detail β (block A β n ∘ f) n) (block A β n ∘ f) ≤ _
  refine h1.trans ?_
  linarith only [h2,mul_le_mul_of_nonneg_left S.many (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hgap hm'.le]

end Test
end
end Astra.Free
