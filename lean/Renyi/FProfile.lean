import Renyi.FControl
import Renyi.OGrid
import Renyi.Lists

/-!
# Counts in each position determine a sum of samples

This is the only part of the sparse scale test that uses the additive
structure of the support of a block. The sampling law can be arbitrary.
-/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Free
open Square
open Many (Alphabet Word)
open Orders (block amp)
noncomputable section

variable {α Γ : Type} [Fintype α] (A : Alphabet α) {n m : ℕ} {β δ : ℝ}

def logBudget := ∑ a, |log (A.p a)|

lemma logBudget_nn : 0 ≤ logBudget A := sum_nonneg fun _ _ => abs_nonneg _

lemma full_word (n : ℕ) : (wordLaw A n).Full := (single A).iid_full A.pos

lemma word_surprise (x : Word α n) : -log ((wordLaw A n).w x) ≤ logBudget A * n := by
  change -log (∏ i, A.p (x i)) ≤ _
  rw [log_prod (fun i _ => (A.pos _).ne'),← sum_neg_distrib]
  refine (sum_le_sum (g := fun _ => logBudget A) ?_).trans_eq ?_
  · exact fun i _ => (neg_le_abs _).trans (single_le_sum
      (f := fun a => |log (A.p a)|) (fun _ _ => abs_nonneg _) (mem_univ (x i)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

def counts (x : Fin m → Word α n) (i : Fin n) (a : α) : Fin (m+1) :=
  ⟨(univ.filter (fun j => x j i = a)).card,
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

lemma counts_value (x : Fin m → Word α n) (β : ℝ) :
    total m (block A β n) x =
      amp β * ∑ i, ∑ a, ((counts x i a).val:ℝ) * Many.term A n β⁻¹ i a := by
  unfold total block Many.val
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  have hh (j : Fin m) : Many.term A n β⁻¹ i (x j i) =
      ∑ a, if x j i = a then Many.term A n β⁻¹ i a else 0 := by simp
  rw [sum_congr rfl (fun j _ => hh j)]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

variable [Fintype Γ]

lemma total_entropy {R : Law Γ} (hr : R.Full) (β : ℝ) (f : Γ → Word α n) (m : ℕ) :
    (R.iid (Fin m)).H (total m (block A β n ∘ f)) ≤
      (n:ℝ)*Fintype.card α*log (m+1:ℝ) := by
  let c := fun x : Fin m → Γ => counts (f ∘ x)
  have hc : Reads c (total m (block A β n ∘ f)) := by
    intro x y h
    change counts (f ∘ x) = counts (f ∘ y) at h
    change total m (block A β n) (f ∘ x) = total m (block A β n) (f ∘ y)
    rw [counts_value,counts_value,h]
  refine (card_entropy _ (R.iid_full hr) _ c hc).trans_eq ?_
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,Nat.cast_add,
    Nat.cast_one]
  ring

lemma many_copies (d : ℕ) (h : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ (d:ℝ)*log (m+1:ℝ) ≤ m*δ := by
  obtain ⟨m,hm,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((Renyi.cost_small (d*log 2) d).eventually (gt_mem_nhds h))).exists
  refine ⟨m,hm,?_⟩
  have hl : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h' := log_le_log (by positivity : (0:ℝ) < m+1)
    (show (m:ℝ)+1 ≤ 2*m by linarith)
  rw [log_mul (by norm_num) (by positivity)] at h'
  have h'' := (div_lt_iff₀' (by positivity : 0 < (m:ℝ))).mp ht
  exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg d)).trans
    (by rw [mul_add]; exact h''.le)

lemma eventually_resolved (hb : 1 < β) (X : Γ → ℝ) :
    ∀ᶠ J : ℕ in atTop, Resolved β X J := by
  unfold Resolved
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro y
  by_cases hxy : X x = X y
  · exact Eventually.of_forall fun _ _ => hxy
  have hp : 0 < |X x-X y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/|X x-X y|) hb
  filter_upwards [eventually_ge_atTop k] with J hJ
  intro he
  rw [level,level,← mul_sub,abs_mul,abs_of_pos (show 0 < 16*β^J by positivity)] at he
  have hh := (div_lt_iff₀ hp).mp (hk.trans_le (pow_le_pow_right₀ hb.le hJ))
  linarith

end
end Astra.Free
