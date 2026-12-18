import Renyi.FPayment

/-! # Total information below the geometric scale -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {Ω C : Type} [Fintype Ω] {P : Law Ω} {m n j J U : ℕ}
  {X : Ω → ℝ} {β R t : ℝ} {c : Ω → C} {A p D E : ℕ → ℝ}

def Resolved (β : ℝ) (X : Ω → ℝ) (J : ℕ) :=
  ∀ x y, |level β X J x - level β X J y| ≤ 1 → X x = X y

lemma tup_entropy (hp : P.Full) (m : ℕ) (c : Ω → C) :
    (P.iid (Fin m)).H (tup m c) = m * P.H c := by
  have h := P.joint_entropy hp (fun _ : Fin m => c)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

lemma pay_many (hp : P.Full) (hb : 1 < β) (hu : 0 < U) (hR : 0 ≤ R) (ht : 0 < t)
    (hj : j ≤ J) (hJ : Resolved β X J) (hf : Fine β X j c)
    (had : ∀ k ∈ Ico j J, ∀ {B : Type} (d : Ω → B), Fine β X k d →
        Nonempty (Advice P β X m k U d (A k) (p k) (D k) (E k))) :
    m * P.H X ≤ (P.iid (Fin m)).H (obs m X c) +
      m * ∑ k ∈ Ico j J, price m (width β) R U t (A k) (p k) (D k) (E k) := by
  induction hj using Nat.decreasingInduction generalizing C with
  | self =>
    rw [Ico_self,sum_empty,mul_zero,add_zero,← tup_entropy hp]
    apply Law.H_mono _ (P.iid_full hp)
    intro x y he
    exact funext fun i => hJ _ _ (hf _ _ (obs_coord m X c i _ _ he))
  | of_succ j hj ih =>
    obtain ⟨W⟩ := had j (mem_Ico.mpr ⟨le_rfl,hj⟩) c hf
    obtain ⟨d,hf',hb'⟩ := pay_one hp hb hu hR ht hf W
    have hd := ih hf' (fun k hk => had k (by
      rw [mem_Ico] at hk ⊢; omega))
    refine hd.trans ((add_le_add hb' le_rfl).trans_eq ?_)
    have he : Ico j J = insert j (Ico (j+1) J) := by
      ext k; simp only [mem_Ico,mem_insert]; omega
    rw [he,sum_insert (by simp),mul_add,add_assoc]

def detail (β : ℝ) (X : Ω → ℝ) (k : ℕ) (x : Ω) := ⌊β^k * X x⌋
def launch (β : ℝ) (X : Ω → ℝ) (k : ℕ) (x : Ω) := ⌊level β X k x⌋

lemma launch_cost (hp : P.Full) (hb : 1 < β) (hn : n ≤ j) :
    P.H (launch β X j) ≤ P.H (detail β X n) + (log 41 + (j-n:ℕ)*log β) := by
  refine (P.H_split hp (detail β X n) _).trans (add_le_add le_rfl ?_)
  have hb0 : 0 < β := by linarith
  have hb1 : 1 ≤ β^(j-n) := one_le_pow₀ hb.le
  have hh : width (16 * β^(j-n)) ≤ 41 * β^(j-n) := by
    unfold width
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 16*β^(j-n) by positivity)]
  rw [← log_pow,← log_mul (by norm_num) (by positivity)]
  apply P.CI_card hp _ _ (by positivity)
  intro x
  refine (floor_width (c := detail β X n) (level β X j) ?_ x).trans hh
  intro y z he
  have hyz : |β^n * X y - β^n * X z| ≤ 1 := floor_close he
  have hx (a : Ω) : level β X j a = 16 * β^(j-n) * (β^n * X a) := by
    unfold level
    rw [← mul_assoc, mul_assoc 16 (β^(j-n)) (β^n),← pow_add,Nat.sub_add_cancel hn]
  rw [hx,hx,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 16*β^(j-n))]
  exact mul_le_of_le_one_right (by positivity) hyz

lemma observe (hp : P.Full) (m : ℕ) (X : Ω → ℝ) (c : Ω → C) :
    (P.iid (Fin m)).H (obs m X c) ≤
      (P.iid (Fin m)).H (total m X) + m * P.H c := by
  let Q := P.iid (Fin m)
  have hq : Q.Full := P.iid_full hp
  have hh := Q.CI_le_H hq (total m X) (tup m c)
  rw [Q.CI_eq hq,show Q.H (tup m c) = _ from tup_entropy hp m c] at hh
  exact sub_le_iff_le_add'.mp hh

lemma underlying_cost (hp : P.Full) (hb : 1 < β) (hu : 0 < U) (hR : 0 ≤ R) (ht : 0 < t)
    (hn : n ≤ j) (hj : j ≤ J) (hJ : Resolved β X J)
    (had : ∀ k ∈ Ico j J, ∀ {B : Type} (d : Ω → B), Fine β X k d →
        Nonempty (Advice P β X m k U d (A k) (p k) (D k) (E k))) :
    m * P.CI (detail β X n) X ≤ (P.iid (Fin m)).H (total m X) +
      m * (log 41 + (j-n:ℕ)*log β +
        ∑ k ∈ Ico j J, price m (width β) R U t (A k) (p k) (D k) (E k)) := by
  have hf : Fine β X j (launch β X j) := fun _ _ h => floor_close h
  have hc := pay_many hp hb hu hR ht hj hJ hf had
  have hs := (observe hp m X (launch β X j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (launch_cost hp hb hn) (Nat.cast_nonneg m)))
  rw [P.CI_refined hp (show Reads X (detail β X n) by intro x y h; simp [detail,h])]
  linarith only [hc,hs]

end
end Astra.Free
