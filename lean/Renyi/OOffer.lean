import Renyi.OLater

/-! # A contract for a block with deferred observations -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square Square.Delay
noncomputable section
variable {Ω : Type} [Fintype Ω] {q B r g C : ℝ} {d : ℕ}
    {P : Law Ω} {X : Ω → ℝ} {J : Finset ℕ} {T : ℕ → Ω → Prop}

def fresh (P : Law Ω) (B : ℝ) (X F : Ω → ℝ) (z : ℝ) :=
  batch P (fun v => ⌊z+B*X v⌋) F

def paired (P : Law Ω) (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (F : Ω → ℝ)
    (d : ℕ) (x : Ω) (z : ℝ) :=
  batch ((P.given (seen B X J d) x).prod P)
    (fun w => ⌊z+(moveOld B X d x w.1+B*X w.2)⌋) (fun w => F w.1)

def prize (T : ℕ → Ω → Prop) (g : ℝ) (d : ℕ) (x : Ω) := exp (g*flag (T d x))

structure Offer (P : Law Ω) (q B : ℝ) (X : Ω → ℝ) (J : Finset ℕ)
    (T : ℕ → Ω → Prop) (g C : ℝ) : Prop where
  order : 1 < q
  base : 64 ≤ B
  tiny : ∀ x, |X x| ≤ 1/512
  full : P.Full
  delays : Delays B X J
  covers : ∀ x, ∃ d ∈ J, T d x
  pos : 0 < C
  pay : 0 < g
  plain : ∀ z, Budget q (fresh P B X (fun _ => 1) z) C
  now : ∀ z, Budget q (fresh P B X (prize T g 0) z) C
  later : ∀ d, 0 < d → ∀ x z, Budget q (paired P B X J (prize T g d) d x z) C

def toll (q b : ℝ) := (9:ℝ)^q*(2^q*b)

lemma fresh_plain (P : Law Ω) (B : ℝ) (X : Ω → ℝ) (hq : 1 < q) (z : ℝ) :
    Budget q (fresh P B X (fun _ => 1) z) (toll q (en P (digit B X) q)) := by
  have he := en_pos P (digit B X) q
  have h := en_budget P (digit B X) (by linarith : 0 < q)
  have ha (x) : |B*X x - digit B X x| ≤ 2 := (round_err _).trans (by norm_num)
  have hh : Budget q (batch P (digit B X) (fun _ => 1)) (2^q * en P (digit B X) q) := by
    have ht' : batch P (digit B X) (fun _ => 1) = hist P (digit B X) := by
      ext i; simp [batch,hist,Law.pr]
    rw [ht']
    exact h.weaken (le_mul_of_one_le_left he.le (one_le_rpow (by norm_num) (by linarith)))
  exact cloud (V := fun v => B*X v) hq (fun _ => zero_le_one) hh ha z

lemma fresh_prize (hq : 1 < q)
    (hn : Budget q (batch P (digit B X) (fun x => flag (T 0 x)))
      (en P (digit B X) q * exp (-(g*q))))
    (z : ℝ) : Budget q (fresh P B X (prize T g 0) z) (toll q (en P (digit B X) q)) := by
  have h := en_budget P (digit B X) (by linarith : 0 < q)
  have ha (x) : |B*X x - digit B X x| ≤ 2 := (round_err _).trans (by norm_num)
  exact cloud (V := fun v => B*X v) (F := prize T g 0) hq
      (fun _ => (exp_pos _).le) (h.bonus (T := T 0) (g := g) hq hn) ha z

lemma paired_hist (P Q : Law Ω) (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) (hq : 1 < q) :
    Budget q (hist (Q.prod P) (together B X d x)) (en P (digit B X) q) := by
  rw [together_hist]
  exact (en_budget P (digit B X) (by linarith : 0 < q)).blur_bound hq
    (hist_nn P (digit B X)) Q (shiftOld B X d x)

omit [Fintype Ω] in
lemma together_error (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) (w : Ω × Ω) :
    |moveOld B X d x w.1 + B*X w.2 - (together B X d x w:ℝ)| ≤ 2 := by
  rw [together,Int.cast_add,shiftOld,digit]
  have h3 := abs_le.mp (round_err (B*X w.2))
  have h4 := abs_le.mp (round_err (moveOld B X d x w.1))
  rw [abs_le]
  constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2]

lemma joint_grid (P Q : Law Ω) (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) (F : Ω → Prop)
    (hq : 1 < q)
    (he : Budget q (shade Q (fun y => flag (F y)) (shiftOld B X d x) (hist P (digit B X)))
      (en P (digit B X) q * exp (-(g*q)))) :
    Budget q (batch (Q.prod P) (together B X d x) (fun w => exp (g*flag (F w.1))))
      (2^q * en P (digit B X) q) := by
  have h1 := paired_hist P Q B X d x hq
  have h2 := together_batch Q P B X d x (fun y => flag (F y))
  have h3 := Eq.mp (congrArg (fun f => Budget q f (en P (digit B X) q * exp (-(g*q))))
    h2.symm) he
  exact Budget.bonus (X := together B X d x) (P := Q.prod P)
    (g := g) (a := en P (digit B X) q) hq (T := fun w => F w.1) h1 h3

lemma prize_cloud (P Q : Law Ω) (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) (F : Ω → ℝ)
    (hq : 1 < q) (hf : ∀ y, 0 ≤ F y)
    (he : Budget q (batch (Q.prod P) (together B X d x) (fun w => F w.1))
      (2^q * en P (digit B X) q)) (z : ℝ) :
    Budget q (batch (Q.prod P) (fun w => ⌊z+(moveOld B X d x w.1+B*X w.2)⌋)
      (fun w => F w.1)) (toll q (en P (digit B X) q)) :=
  cloud (V := fun w : Ω × Ω => moveOld B X d x w.1 + B*X w.2)
    (P := Q.prod P) (X := together B X d x) (F := fun w => F w.1) hq
    (fun w => hf w.1) he (together_error B X d x) z

lemma paired_prize (hq : 1 < q)
    (hl : ∀ d : ℕ, 0 < d → ∀ x,
      Budget q (shade (P.given (seen B X J d) x) (fun y => flag (T d y))
        (shiftOld B X d x) (hist P (digit B X))) (en P (digit B X) q * exp (-(g*q))))
    (d : ℕ) (hd : 0 < d) (x : Ω) (z : ℝ) :
    Budget q (paired P B X J (prize T g d) d x z) (toll q (en P (digit B X) q)) := by
  unfold paired
  exact prize_cloud P (P.given (seen B X J d) x) B X d x (prize T g d) hq
    (fun y => (exp_pos _).le) (joint_grid P (P.given (seen B X J d) x) B X d x
      (T d) hq (hl d hd x)) z

lemma offer_of_grid (hq : 1 < q) (hb : 64 ≤ B) (hx : ∀ x, |X x| ≤ 1/512) (hp : P.Full)
    (hJ : Delays B X J) (ht : ∀ x, ∃ d ∈ J, T d x) (hg : 0 < g)
    (hn : Budget q (batch P (digit B X) (fun x => flag (T 0 x)))
      (en P (digit B X) q * exp (-(g*q))))
    (hl : ∀ d : ℕ, 0 < d → ∀ x,
      Budget q (shade (P.given (seen B X J d) x) (fun y => flag (T d y))
        (shiftOld B X d x) (hist P (digit B X))) (en P (digit B X) q * exp (-(g*q)))) :
    Offer P q B X J T g (toll q (en P (digit B X) q)) := by
  have he := en_pos P (digit B X) q
  exact ⟨hq,hb,hx,hp,hJ,ht,by unfold toll; positivity,hg,fresh_plain P B X hq,
    fresh_prize hq hn,paired_prize hq hl⟩

end
end Astra.Orders
