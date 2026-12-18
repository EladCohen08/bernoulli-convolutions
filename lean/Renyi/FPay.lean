import Renyi.FAlternative
import Renyi.OLedger

/-!
# Propagating a weighted histogram

The weight records successful blocks. One application treats a restriction
on the fresh letters. A second application will reward a dispersed past.
-/
open Real Finset Function
open scoped Classical
namespace Astra.Free
open Square Orders
noncomputable section

variable {Ω : Type} {B q a g D : ℝ} {N : ℕ}

def score (F : Fin N → Ω → Prop) (j : ℕ) (x : Ω) :=
  ∑ i : Fin N, if i.val < j then flag (F i x) else 0

def pay (F : Fin N → Ω → Prop) (g : ℝ) (j : ℕ) (x : Ω) := exp (g * score F j x)

lemma score_end (F : Fin N → Ω → Prop) (x : Ω) :
    score F N x = ∑ i, flag (F i x) := by simp [score]

lemma pay_step (F : Fin N → Ω → Prop) (g : ℝ) (j : Fin N) (x : Ω) :
    pay F g (j.val+1) x = pay F g j.val x * exp (g*flag (F j x)) := by
  unfold pay score
  have he (i : Fin N) : (if i.val < j.val+1 then flag (F i x) else 0) =
      (if i.val < j.val then flag (F i x) else 0) + if i = j then flag (F j x) else 0 := by
    by_cases hi : i = j
    · simp [hi]
    have hn : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [hi,show i.val < j.val+1 ↔ i.val < j.val by omega]
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_ite_eq',
    ite_eq_left (mem_univ _),mul_add,exp_add]

lemma pay_eq (F : Fin N → Ω → Prop) (g : ℝ) (j : ℕ) {x y : Ω}
    (h : ∀ i : Fin N, i.val < j → (F i x ↔ F i y)) : pay F g j x = pay F g j y := by
  unfold pay score
  congr 2
  exact sum_congr rfl fun i _ => by by_cases hi : i.val < j <;> simp [hi,h]

variable [Fintype Ω] {P : Law Ω} {X : Ω → ℝ}

def bank (P : Law Ω) (B : ℝ) (X : Ω → ℝ) (F : Fin N → (Fin N → Ω) → Prop)
    (g : ℝ) (j : ℕ) := batch (P.iid (Fin N)) (slot B X j) (pay F g j)

lemma propagate {F : Fin N → (Fin N → Ω) → Prop} (hq : 1 < q)
    (h : ∀ j : Fin N, ∀ a, Budget q (bank P B X F g j.val) a →
      Budget q (bank P B X F g (j.val+1)) (D*a)) :
    Budget q (bank P B X F g N) (D^N) := by
  suffices ∀ j ≤ N, Budget q (bank P B X F g j) (D^j) from this _ le_rfl
  intro j hj
  induction j with
  | zero =>
    have he : bank P B X F g 0 = fun i => flag (0 = i) := by
      ext i
      simp [bank,batch,pay,score,slot,front_zero]
    rw [he,pow_zero]
    exact point hq _
  | succ j ih =>
    rw [pow_succ']
    exact h ⟨j,hj⟩ _ (ih (by omega))

def entry (T : Fin N → Ω → Prop) (i : Fin N) (x : Fin N → Ω) := T i (x i)

lemma fresh_bank (P : Law Ω) (X : Ω → ℝ) (hb : 0 < B) (T : Fin N → Ω → Prop)
    (g : ℝ) (j : Fin N) (i : ℤ) :
    bank P B X (entry T) g (j.val+1) i = (P.iid (Fin N)).E (fun x =>
      pay (entry T) g j.val x *
      fresh P B X (fun y => exp (g*flag (T j y))) (B*front B X j.val x) i) := by
  rw [bank,batch,← P.resample j]
  apply Law.cong
  intro x
  rw [fresh,batch,← P.mul]
  apply P.cong
  intro y
  have he : pay (entry T) g j.val (update x j y) = pay (entry T) g j.val x :=
    pay_eq _ _ _ fun i hi => by simp only [entry,update_of_ne (show i ≠ j from ne_of_lt hi)]
  rw [pay_step,he,slot,front_fresh hb]
  simp only [entry,update_self,mul_assoc]

lemma fresh_bound {T : Fin N → Ω → Prop} (hq : 1 < q) (hb : 64 ≤ B)
    (hx : ∀ x, |X x| ≤ 1/512)
    (ht : ∀ i, Budget q (batch P (digit B X) (fun x => flag (T i x)))
        (en P (digit B X) q * exp (-(g*q)))) :
    Budget q (bank P B X (entry T) g N) ((7^(q-1)*toll q (en P (digit B X) q))^N) := by
  have hb0 : 0 < B := by linarith
  have hc : 0 < toll q (en P (digit B X) q) := by
    unfold Orders.toll; have := en_pos P (digit B X) q; positivity
  apply propagate hq
  intro j a ha
  rw [funext (fresh_bank P X hb0 T g j)]
  let K := fun x : Fin N → Ω => fresh P B X (fun y => exp (g*flag (T j y))) (B*front B X j.val x)
  refine carry (B := B) (P.iid (Fin N)) (F := pay (entry T) g j.val) (c := slot B X j.val)
    (fun _ => (exp_pos _).le) hq hc ha (M := K)
    (fun _ => batch_nn _ _ (fun _ => (exp_pos _).le)) ?_ ?_
  · intro x
    exact fresh_prize (T := fun _ => T j) hq (ht j) _
  intro x v hv
  obtain ⟨y,_,rfl⟩ := nonempty_batch hv
  apply anchor hb
  rw [abs_mul,abs_of_pos hb0]
  exact mul_le_of_le_one_right hb0.le ((hx _).trans (by norm_num))

end
end Astra.Free
