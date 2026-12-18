import Many.Mahler

/-! # Lower certificates from recoverable prefix information -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Many
open Information
open Overlap (observed)
noncomputable section

private lemma budget {Ω α B : Type} [Fintype Ω] [Fintype α]
    {w : Ω → ℝ} {c : Ω → B} {d : Ω → α}
    (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (A : Ω → α → ℝ) (hA : ∀ x i, 0 ≤ A x i) (htot : ∀ x, ∑ i, A x i ≤ 1)
    (hcell : ∀ x y, c x = c y → A x = A y) :
    ∑ x, w x * (A x (d x) / post w c d x (d x)) ≤ 1 := by
  let q := post w c d
  let F (i : α) (x : Ω) := A x i / q x i
  have ht (i : α) :
      ∑ x, w x * F i x * q x i = ∑ y, if d y = i then w y * F i y else 0 := by
    apply post_test hw
    intro x y h
    unfold F q
    rw [hcell x y h,post_eq w d h]
  calc
    _ = ∑ i, ∑ x, w x * F i x * q x i := by
      simp_rw [ht]
      rw [sum_comm]
      simp [F,q]
    _ ≤ ∑ x, w x := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      simp_rw [mul_assoc, ← mul_sum]
      apply mul_le_of_le_one_right (hw x).le
      refine le_trans ?_ (htot x)
      refine sum_le_sum fun i _ => ?_
      unfold F
      by_cases h : q x i = 0
      · simp [h,hA]
      · rw [div_mul_cancel₀ _ h]
    _ = 1 := hs

variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ} {m : ℕ} {B : Type}

/-- A label on m letters recoverable from every longer exact sum. -/
def Readable (lam : ℝ) (r : Word α m → B) : Prop :=
  ∀ n (u v : Word α m) (x y : Word α n),
    val A m lam u + lam^m * val A n lam x = val A m lam v + lam^m * val A n lam y →
      r u = r v

/-- The set of possible prefix labels given the total has size at most K. -/
def ListBound (lam : ℝ) (r : Word α m → B) (K : ℝ) : Prop :=
  ∀ n (t : ℝ), ∃ L : Finset B, L.card ≤ K ∧
    ∀ (u : Word α m) (v : Word α n), val A m lam u + lam^m * val A n lam v = t → r u ∈ L

lemma list_step (hl : 0 < lam) {r : Word α m → B} {K : ℝ} (hk : 0 < K)
    (h : ListBound A lam r K) (n : ℕ) :
    observed (letters A m).wt r - log K + entropy A lam n ≤ entropy A lam (m+n) := by
  choose L hL hmem using h n
  let w := (letters A m).wt
  let Q (z : B) := ∑ i, if r i = z then w i else 0
  let P (u : Word α m) := Q (r u)
  let R (x : Word α (m+n)) (u : Word α m) :=
    if r u ∈ L (val A (m+n) lam x) then w u / (P u * K) else 0
  have hp (u) : 0 < P u := mass_pos (positive A _) r _
  have hr (x i) : 0 ≤ R x i := by
    unfold R
    split
    · exact div_nonneg (positive ..).le (mul_pos (hp _) hk).le
    · exact le_rfl
  have ht (x) : ∑ i, R x i ≤ 1 := by
    let S := L (val A (m+n) lam x)
    calc
      _ = ∑ i, ∑ z ∈ S, (if r i = z then w i else 0) / (Q z * K) := by
        refine sum_congr rfl fun i _ => ?_
        simp [R,S,P,ite_div]
      _ ≤ ∑ _z ∈ S, 1 / K := by
        rw [sum_comm]
        refine sum_le_sum fun z _ => ?_
        rw [← sum_div]
        change Q z / (Q z * K) ≤ 1 / K
        by_cases hz : Q z = 0
        · simp [hz,hk.le]
        · rw [← div_div,div_self hz]
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one hk]
        exact hL _
  have hc (x y) (he : val A (m+n) lam x = val A (m+n) lam y) : R x = R y := by
    simp only [R,he]
  have hb := budget (d := leftPart m n) (positive A _) (letters A _).mass_one R hr ht hc
  have hpair (i : Word α m) (x : Word α n) :
      1 + -log K + -log (P i) + -log (prob A lam n x) ≤
      -log (prob A lam (m+n) (Fin.append i x)) +
      R (Fin.append i x) i /
        post (letters A (m+n)).wt (val A (m+n) lam) (leftPart m n) (Fin.append i x) i := by
    unfold R
    rw [posterior_append A hl,append_value,ite_eq_left (hmem _ i x rfl)]
    have hi : 0 < w i := positive A _ _
    have hx := prob_pos A lam n x
    have hy := prob_pos A lam (m+n) (Fin.append i x)
    have hi' := hp i
    have H := log_le_sub_one_of_pos (by positivity :
      0 < w i / (P i * K) / (w i * prob A lam n x / prob A lam (m+n) (Fin.append i x)))
    rw [log_div (by positivity) (by positivity), log_div hi.ne' (mul_pos hi' hk).ne', log_mul hi'.ne' hk.ne',
      log_div (by positivity) hy.ne', log_mul hi.ne' hx.ne'] at H
    unfold w at *
    linarith only [H]
  have hh : 1 + -log K + observed w r + entropy A lam n ≤ entropy A lam (m+n) + 1 := by
    refine le_trans ?_ (add_le_add le_rfl hb)
    unfold entropy observed
    rw [← sum_add_distrib, ← (Fin.appendEquiv (α := α) m n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.appendEquiv,Equiv.coe_fn_mk,left_append,append_wt,← mul_add]
    refine le_trans ?_ (sum_le_sum (fun i _ => sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hpair i x) (mul_nonneg (positive ..).le (positive ..).le)))
    simp only [mul_add,sum_add_distrib,mul_one]
    simp_rw [← sum_mul,← mul_sum,Tensor.Law.mass_one,mul_one]
    rw [Tensor.Law.mass_one,one_mul, sum_comm (f := fun i x => (letters A m).wt i * (letters A n).wt x * -log (prob A lam n x))]
    simp_rw [← sum_mul,Tensor.Law.mass_one,one_mul]
    exact le_rfl
  unfold w at hh
  linarith only [hh]

theorem list_bound (hl : 0 < lam) (hm : 0 < m) {r : Word α m → B}
    {K : ℝ} (hk : 0 < K) (h : ListBound A lam r K) :
    observed (letters A m).wt r - log K ≤ m * rate A lam := by
  let d := observed (letters A m).wt r - log K
  have hh (k : ℕ) : k * d ≤ entropy A lam (k*m) := by
    induction k with
    | zero => simpa using entropy_nonneg A lam 0
    | succ k ih =>
      rw [Nat.succ_mul,add_comm (k*m),Nat.cast_succ,add_mul,one_mul,add_comm _ d]
      exact (add_le_add_right ih d).trans (list_step A hl hk h _)
  have ht : Tendsto (fun k : ℕ => k*m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  apply ge_of_tendsto ((entropy_limit A lam).comp ht |>.const_mul (m:ℝ))
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply,Nat.cast_mul]
  have hk' : 0 < (k:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (hh k) hm'.le]

theorem label_bound (hl : 0 < lam) (hm : 0 < m) {r : Word α m → B}
    (h : Readable A lam r) : observed (letters A m).wt r ≤ m * rate A lam := by
  have hlst : ListBound A lam r 1 := by
    intro n t
    by_cases he : ∃ (u : Word α m) (v : Word α n), val A m lam u + lam^m * val A n lam v = t
    · obtain ⟨i,j,hij⟩ := he
      exact ⟨{r i},by simp,fun u v huv => mem_singleton.mpr (h n u i v j (huv.trans hij.symm))⟩
    · exact ⟨∅,by simp,fun u v huv => (he ⟨u,v,huv⟩).elim⟩
  simpa using list_bound A hl hm zero_lt_one hlst

end
end Astra.Many
#print axioms Astra.Many.label_bound
