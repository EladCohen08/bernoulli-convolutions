import Renyi.FPay

/-! # The small-union alternative -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section

variable {Ω D : Type} [Fintype Ω] [Fintype D] {P : Law Ω} {q B : ℝ}

lemma union_budget (hq : 1 < q) (c : Ω → ℤ) (E : D → Ω → Prop)
    (h : ∀ d, Budget q (batch P c (fun x => flag (E d x))) B) :
    Budget q (batch P c (fun x => flag (∃ d, E d x))) ((Fintype.card D:ℝ)^q * B) := by
  have hh := blend (s := univ) (w := fun _ => 1)
    (K := fun d => batch P c (fun x => flag (E d x))) hq.le (fun _ _ => zero_le_one)
    (fun _ _ => batch_nn P _ fun _ => flag_nonneg _) (fun d _ => h d)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  refine hh.mono (by linarith) (batch_nn _ _ fun _ => flag_nonneg _) ?_
  intro i
  unfold batch
  rw [← P.sumE]
  apply P.mono
  intro x
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (flag_nonneg _)
  by_cases he : ∃ d, E d x
  · obtain ⟨d,hd⟩ := he
    exact (flag_one _).trans ((flag_true hd).ge.trans (single_le_sum
      (f := fun d => flag (E d x)) (fun _ _ => flag_nonneg _) (mem_univ d)))
  simp only [flag_false he]
  exact sum_nonneg fun _ _ => flag_nonneg _

variable {α : Type} [Fintype α] {A : Alphabet α} {β δ g : ℝ}
    {n M J N r : ℕ} {S : Test A β δ}

def lowCost (A : Alphabet α) (β q δ : ℝ) (n r : ℕ) :=
  (r+1:ℝ)^q*((5:ℝ)^(q-1)*smallCost A β q δ n)

lemma smallCost_pos (A : Alphabet α) (β δ : ℝ) (q : ℝ) (n : ℕ) :
    0 < smallCost A β q δ n := by
  unfold smallCost
  rw [← exact_en]
  exact mul_pos (rpow_pos_of_pos (exp_pos _) _) (en_pos ..)

namespace Window
variable (W : Window S n r M J)

lemma passing (hq : 1 < q) (s : Finset ℕ) (i : Fin N) :
    Budget q (batch (wordLaw A M) (Orders.bin A β M) (fun x => flag (W.pass s i x)))
      (lowCost A β q δ n r) := by
  let E := fun (d : Fin (r+1)) (x : Word α M) => S.thin n M J s (origin M i.val d.val) ∧
    S.allowed M J s (origin M i.val d.val) ((W.cut d).read x)
  unfold lowCost
  rw [show (r+1:ℝ) = Fintype.card (Fin (r+1)) by simp]
  apply union_budget hq _ E
  intro d
  by_cases h : S.thin n M J s (origin M i.val d.val)
  · simpa only [E,h,true_and] using (W.cut d).insert_budget hq (W.fits d) h
  have hb := smallCost_pos A β δ q n
  intro t
  simp only [batch,E,h,false_and,flag_false (show ¬False from id),zero_mul,
    Law.const,zero_rpow (by linarith : q ≠ 0),sum_const_zero]
  positivity

lemma low_bank (hq : 1 < q) (hB : 64 ≤ β^M) (s : Finset ℕ)
    (h : lowCost A β q δ n r ≤ coarse A β q M * exp (-(g*q))) :
    Budget q (bank (wordLaw A M) (β^M) (block A β M)
      (entry (W.pass (N := N) s)) g N)
      ((7^(q-1)*Orders.toll q (coarse A β q M))^N) :=
  fresh_bound (P := wordLaw A M) (X := block A β M) (T := W.pass s) (g := g)
    hq hB (block_bound A S.hb M) (fun i => (W.passing hq s i).weaken h)

end Window
end
end Astra.Free
