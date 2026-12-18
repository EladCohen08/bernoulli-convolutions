import Renyi.FHistory

/-! # Refinement cost is quadratic in the probability of activity -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

def quietRate (m : ℕ) (M : ℝ) := M*m+(m:ℝ)^2+M
def edgeRate (m : ℕ) (M R : ℝ) (U : ℕ) := R*m/U + exp (-R)*M*m
def price (m : ℕ) (M R : ℝ) (U : ℕ) (t A p D E : ℝ) : ℝ :=
  edgeRate m M R U*A + R*(m:ℝ)^2*(t*D + p^2/t) + quietRate m M*E

lemma cross {a p d t : ℝ} (ht : 0 < t) (ha : a ≤ p) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    a*d ≤ t*d + p^2/t := by
  rcases le_total a t with h|h
  · exact (mul_le_mul_of_nonneg_right h hd).trans (le_add_of_nonneg_right (by positivity))
  refine (mul_le_of_le_one_right (ht.le.trans h) hd').trans
    (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  apply (le_div_iff₀ ht).mpr
  exact (mul_le_mul ha (h.trans ha) ht.le (ht.le.trans (h.trans ha))).trans_eq (sq p).symm

lemma bill_le {m U : ℕ} {B A D E M R t x p d e : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (ht : 0 < t)
    (hB : B ≤ A / U) (hA : A ≤ x) (hp : A ≤ p)
    (hD : 0 ≤ D) (hD' : D ≤ 1) (hd : D ≤ d) (he : E ≤ e) :
    bill m M R B A D E ≤ price m M R U t x p d e := by
  have hb : B ≤ x / U := hB.trans (div_le_div_of_nonneg_right hA (by positivity))
  have hh : A * D ≤ t*d+p^2/t :=
    (cross ht hp hD hD').trans (add_le_add (mul_le_mul_of_nonneg_left hd ht.le) le_rfl)
  unfold bill
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m))
      (mul_le_mul_of_nonneg_left hh (sq_nonneg _))) hR)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg m)) (by positivity)))
    (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_
  unfold price edgeRate quietRate
  ring

variable {Ω C : Type} [Fintype Ω] {P : Law Ω} {m j U : ℕ} {X : Ω → ℝ} {β R t : ℝ} {c : Ω → C}

/-- A second law supplies advice. The sampling law P may favor very rare outcomes. -/
structure Advice (P : Law Ω) (β : ℝ) (X : Ω → ℝ) (m j U : ℕ) (c : Ω → C)
    (A p D E : ℝ) where
  a : Ω → Prop
  b : Ω → Prop
  e : Ω → Prop
  z : Ω → ℝ
  v : Ω → ℝ
  pre : Reads c a
  zpre : Reads c z
  vpre : Reads c v
  active : P.pr a ≤ A
  shadow : P.pr a ≤ p
  broad : P.pr b ≤ D
  errors : P.pr e ≤ E
  usual : ∀ x, ¬a x → ¬e x → m * |residual β X j z x| ≤ 1/16
  usual' : ∀ x, ¬a x → ¬b x → m * |residual β X j z x| ≤ 1/16
  sharp : ∀ x, ¬b x → m * |residual β X j v x| ≤ mesh U

lemma obs_cost (hp : P.Full) {d : Ω → ℤ} {B : ℝ}
    (hc : ∀ i : Fin m, (P.iid (Fin m)).CI (obs m X c) (fun x => d (x i)) ≤ B) :
    (P.iid (Fin m)).H (obs m X (pair c d)) ≤
      (P.iid (Fin m)).H (obs m X c) + m*B := by
  let Q := P.iid (Fin m)
  have hq : Q.Full := P.iid_full hp
  have hh : Reads (pair (obs m X c) (tup m d)) (obs m X (pair c d)) := by
    intro x y he
    have h := pair_left (obs m X c) (tup m d) x y he
    refine Prod.ext (pair_left (total m X) (tup m c) x y h) ?_
    exact funext fun i => Prod.ext (obs_coord m X c i _ _ h)
      (congrFun (pair_right (obs m X c) (tup m d) x y he) i)
  refine (Q.H_mono hq hh).trans ?_
  have ht : Q.CI (obs m X c) (tup m d) ≤ m*B := by
    refine (Q.CI_many hq _ (fun i x => d (x i))).trans ?_
    refine (sum_le_sum (fun i _ => hc i)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Q.CI_eq hq] at ht
  exact (sub_le_iff_le_add'.mp ht)

lemma pay_one (hp : P.Full) (hb : 1 < β) (hu : 0 < U) (hR : 0 ≤ R)
    (ht : 0 < t) (hf : Fine β X j c) {A p D E : ℝ}
    (W : Advice P β X m j U c A p D E) :
    ∃ d : Ω → ℤ, Fine β X (j+1) (pair c d) ∧
      (P.iid (Fin m)).H (obs m X (pair c d)) ≤ (P.iid (Fin m)).H (obs m X c) +
        m * price m (width β) R U t A p D E := by
  obtain ⟨u,hg,hh⟩ := choose_offset P (residual β X j W.z) W.a hu
  refine ⟨code u (residual β X j W.z),fine_next W.zpre,obs_cost hp ?_⟩
  intro i
  exact (step hp i hg (mesh_bounds hu).1 (width_pos β).le hR
    (obs_width hb hf W.zpre i) (obs_active W.pre) (obs_alert W.zpre)
    (obs_guess W.pre W.zpre W.vpre i) W.usual W.usual' W.sharp).trans
    (bill_le (width_pos β).le hR ht hh W.active W.shadow
      (prob_nn ..) (prob_one ..) W.broad W.errors)

end
end Astra.Free
