import Renyi.FMany

/-! # Spaced times inside one block -/
open Real Finset Function
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β δ : ℝ}
  {n M J N r K l : ℕ} {S : Test A β δ} {W : Window S n r M J}

def track (M l : ℕ) (e : Fin K) :=
  (Ico (l*M) ((l+1)*M)).filter fun t => t+K ≤ (l+1)*M ∧ t%K=e.val

lemma track_ge {e : Fin K} (t) (h : t ∈ track M l e) : l*M ≤ t :=
  (mem_Ico.mp (mem_filter.mp h).1).1
lemma track_lt {e : Fin K} (t) (h : t ∈ track M l e) : t < (l+1)*M :=
  (mem_Ico.mp (mem_filter.mp h).1).2
lemma track_le {e : Fin K} (t) (h : t ∈ track M l e) : t+K ≤ (l+1)*M :=
  (mem_filter.mp h).2.1
lemma track_apart {e : Fin K} (t) (h : t ∈ track M l e)
    (u) (hu : u ∈ track M l e) (htu : t < u) : t+K ≤ u := by
  have h1 := (mem_filter.mp h).2.2
  have h2 := (mem_filter.mp hu).2.2
  have ht := Nat.mod_add_div t K
  have hv := Nat.mod_add_div u K
  have hh : t/K < u/K := by
    by_contra! he
    have := Nat.mul_le_mul_left K he
    omega
  have hh' := Nat.mul_le_mul_left K hh
  rw [Nat.mul_succ] at hh'
  omega

namespace Schedule
variable (V : Schedule W N) (e : Fin K) (θ g : ℝ)

def good (l : Fin N) (x : Fin N → Word α M) := θ*M ≤ V.hits (track M l.val e) x

lemma good_eq (i : Fin N) (x y : Fin N → Word α M)
    (h : ∀ s < (i.val+1)*M, V.light s x = V.light s y) :
    V.good e θ i x = V.good e θ i y := by
  have he : V.hits (track M i.val e) x = V.hits (track M i.val e) y :=
    sum_congr rfl fun t ht => congrArg flag (h t (track_lt _ ht))
  rw [good,good,he]

lemma pay_known (l : ℕ) : V.Known (l*M) (pay (V.good e θ) g l) := by
  intro x y h
  apply pay_eq
  intro i hi
  exact (V.good_eq e θ i x y (fun s hs => h s
    (hs.le.trans (Nat.mul_le_mul_right M hi)))).to_iff

lemma free_update (j : Fin N) (x : Fin N → Word α M) (y : Word α M) :
    pay (V.good e θ) g (j.val+1) (update x j y) = pay (V.good e θ) g (j.val+1) x := by
  apply pay_eq
  intro i hi
  exact (V.good_eq e θ i _ _ (fun s hs => V.light_early x j y
    (hs.trans_le (Nat.mul_le_mul_right M hi)))).to_iff

lemma paid_ball (hk : Skip S K) (l : Fin N) (z : ℝ) :
    (pastLaw A M N).E (fun x =>
      pay (V.good e θ) g l.val x * flag (V.good e θ l x) *
      flag (|old A β l.val x-z| ≤ 1)) ≤
    exp (-(loss S.T.L*(θ*M))) * (pastLaw A M N).E (fun x =>
      pay (V.good e θ) g l.val x * flag (|old A β l.val x-z| ≤ 2*β^M)) := by
  have : Nonempty (Fin N) := ⟨l⟩
  exact threshold_ball (s := track M l.val e) hk (fun _ => (exp_pos _).le)
    (V.pay_known e θ g l.val) track_ge track_le track_apart z (θ*M)

lemma high_step (l : Fin N) (v : ℤ) :
    bank (wordLaw A M) (β^M) (block A β M) (V.good e θ) g (l.val+1) v =
    (pastLaw A M N).E (fun x => pay (V.good e θ) g l.val x *
      exp (g*flag (V.good e θ l x)) *
      (wordLaw A M).pr (fun y => ⌊old A β l.val x + β^M * block A β M y⌋ = v)) := by
  rw [bank,batch,← (wordLaw A M).resample l]
  apply Law.cong
  intro x
  have hb := S.hb
  rw [Law.pr,← Law.mul]
  apply Law.cong
  intro y
  rw [V.free_update e θ g l x y,pay_step,slot,front_fresh (by positivity)]
  rfl

end Schedule
end
end Astra.Free
