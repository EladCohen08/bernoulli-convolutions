import Overlap.Rate

/-! # An entropy gain from an excluded alternative
On every fiber at least one of u and v is impossible. The elementary
logarithm inequality therefore saves at least the smaller of two
test weights, with no equality assumption on the word probabilities. -/
open Real Finset
open scoped Classical
namespace Astra.Overlap
open Information
noncomputable section

section Finite
variable {Ω α B : Type*} [Fintype Ω] [Fintype α]
    {w : Ω → ℝ} {c : Ω → B} {d : Ω → α}

lemma excluded_budget (hw : ∀ x, 0 < w x) (u v : α)
    (he : ∀ x y, d x = u → d y = v → c x ≠ c y)
    (A : Ω → α → ℝ) (hA : ∀ x i, 0 ≤ A x i)
    (hcell : ∀ x y, c x = c y → A x = A y) :
    ∑ x, w x * (A x (d x) / post w c d x (d x)) ≤
    ∑ x, w x * ((∑ i, A x i) - min (A x u) (A x v)) := by
  let q := post w c d
  let F (i : α) (x : Ω) := A x i / q x i
  have ht (i : α) :
      ∑ x, w x * F i x * q x i = ∑ y, if d y = i then w y * F i y else 0 := by
    apply post_test hw
    intro x y h
    unfold F q
    rw [hcell x y h,post_eq w d h]
  have hz (x) : q x u = 0 ∨ q x v = 0 := by
    have no (i) (h : ∀ y, c y = c x → d y ≠ i) : q x i = 0 := by
      unfold q post
      rw [sum_eq_zero,zero_div]
      intro y _
      by_cases hy : c y = c x
      · simp [hy,h y hy]
      · simp [hy]
    by_cases h : ∃ y, c y = c x ∧ d y = u
    · obtain ⟨y,hy,hu⟩ := h
      exact .inr (no v fun z h' hv => he y z hu hv (hy.trans h'.symm))
    · push Not at h
      exact .inl (no u h)
  calc
    _ = ∑ i, ∑ x, w x * F i x * q x i := by
      simp_rw [ht]
      rw [sum_comm]
      simp [F,q]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      simp_rw [mul_assoc, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hw x).le
      rw [le_sub_comm, ← sum_sub_distrib]
      have hnn (i) (_ : i ∈ (univ : Finset α)) : 0 ≤ A x i - F i x * q x i := by
        unfold F
        by_cases h : q x i = 0
        · simp [h,hA]
        · rw [div_mul_cancel₀ _ h,sub_self]
      rcases hz x with h|h
      · exact (min_le_left ..).trans ((by simp [h] : A x u ≤ A x u - F u x * q x u).trans
          (single_le_sum hnn (mem_univ u)))
      · exact (min_le_right ..).trans ((by simp [h] : A x v ≤ A x v - F v x * q x v).trans
          (single_le_sum hnn (mem_univ v)))

end Finite

variable {p lam : ℝ} (hp : 0 < p) (hu : p < 1)
abbrev Word (n : ℕ) := Fin n → Bool

def leftPart (m n : ℕ) (x : Word (m+n)) : Word m :=
  ((Fin.appendEquiv (α := Bool) m n).symm x).1

@[simp] lemma left_append {m n : ℕ} (u : Word m) (v : Word n) :
    leftPart m n (Fin.append u v) = u :=
  congrArg Prod.fst ((Fin.appendEquiv (α := Bool) m n).symm_apply_apply (u,v))

lemma posterior_append (hl : 0 < lam) {m n : ℕ} (u : Word m) (v : Word n) :
    post (coin (m+n) p hp hu).wt (value (m+n) lam) (leftPart m n) (Fin.append u v) u =
      (coin m p hp hu).wt u * prob hp hu lam n v /
        prob hp hu lam (m+n) (Fin.append u v) := by
  unfold post
  congr 1
  rw [← (Fin.appendEquiv (α := Bool) m n).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,left_append,append_wt,append_value]
  rw [sum_eq_single u]
  · unfold prob mass
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp [mul_eq_mul_left_iff,(pow_pos hl m).ne',mul_ite]
  · intro b _ h
    simp [h]
  · simp

def test (lam : ℝ) (m : ℕ) (g : ℝ → ℝ) (x : ℝ) (u : Word m) :=
  (coin m p hp hu).wt u * (g ((x - value m lam u)/lam^m) / g x) / lam^m

def cost (lam : ℝ) {m : ℕ} (u v : Word m) (g : ℝ → ℝ) (x : ℝ) :=
  (∑ i, test hp hu lam m g x i) - min (test hp hu lam m g x u) (test hp hu lam m g x v)

def extend (lam : ℝ) (n : ℕ) (t : ℝ) (x : Word n) :=
  value n lam x + lam^n * t

lemma extend_append (lam : ℝ) {m n : ℕ} (t : ℝ) (u : Word m) (v : Word n) :
    extend lam (m+n) t (Fin.append u v) = value m lam u + lam^m * extend lam n t v := by
  unfold extend
  rw [append_value,pow_add]
  ring

def meanAt (lam : ℝ) (n : ℕ) (t : ℝ) (F : ℝ → ℝ) :=
  ∑ x, (coin n p hp hu).wt x * F (extend lam n t x)

private lemma pointwise (hl : 0 < lam) {m n : ℕ} (u : Word m) (v : Word n)
    (t : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) :
    1 - log (lam^m) + (-log (prob hp hu lam n v) + log (g (extend lam n t v))) ≤
      -log (prob hp hu lam (m+n) (Fin.append u v)) + log (g (extend lam (m+n) t (Fin.append u v))) +
      test hp hu lam m g (extend lam (m+n) t (Fin.append u v)) u /
        post (coin (m+n) p hp hu).wt (value (m+n) lam) (leftPart m n) (Fin.append u v) u := by
  rw [posterior_append hp hu hl,test,extend_append,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pow_pos hl m).ne']
  let X := value m lam u + lam^m * extend lam n t v
  let Y := extend lam n t v
  have h := positive hp hu m u
  have hN := prob_pos hp hu lam (m+n) (Fin.append u v)
  have hn := prob_pos hp hu lam n v
  have h1 := hg X
  have h2 := hg Y
  have hL := log_le_sub_one_of_pos (by positivity :
      0 < (coin m p hp hu).wt u * (g Y / g X) / lam^m /
        ((coin m p hp hu).wt u * prob hp hu lam n v / prob hp hu lam (m+n) (Fin.append u v)))
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul h.ne' (by positivity),log_div h2.ne' h1.ne',log_div (by positivity) hN.ne',
    log_mul h.ne' hn.ne'] at hL
  unfold X Y at hL
  linarith only [hL]

/-- A deterministic inequality for every common infinite tail t. -/
theorem finite_gain (hl : 0 < lam) {m : ℕ} (u v : Word m)
    (n : ℕ) (he : ∀ x y : Word n,
      value m lam u + lam^m * value n lam x ≠ value m lam v + lam^m * value n lam y)
    (t : ℝ) (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) :
    1 - log (lam^m) + (entropy hp hu lam n + meanAt hp hu lam n t (fun x => log (g x))) ≤
      entropy hp hu lam (m+n) + meanAt hp hu lam (m+n) t (fun x => log (g x)) +
        meanAt hp hu lam (m+n) t (cost hp hu lam u v g) := by
  let N := m+n
  let L := coin N p hp hu
  let A (x : Word N) := test hp hu lam m g (extend lam N t x)
  have hdis (x y : Word (m+n)) (hx : leftPart m n x = u) (hy : leftPart m n y = v) :
      value (m+n) lam x ≠ value (m+n) lam y := by
    obtain ⟨⟨i,j⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) m n).surjective x
    obtain ⟨⟨k,l⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) m n).surjective y
    simp only [Fin.appendEquiv,Equiv.coe_fn_mk,left_append,append_value] at *
    subst i k
    exact he j l
  have hpos (x) (i) : 0 ≤ A x i := by
    unfold A test
    exact div_nonneg (mul_nonneg (positive ..).le (div_nonneg (hg _).le (hg _).le))
      (pow_pos hl _).le
  have hc (x y : Word N) (h : value N lam x = value N lam y) : A x = A y := by
    unfold A extend
    rw [h]
  have hb := excluded_budget (positive hp hu _ ) u v hdis A hpos hc
  refine le_trans ?_ (add_le_add le_rfl hb)
  unfold entropy observed meanAt
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← (Fin.appendEquiv (α := Bool) m n).sum_comp,Fintype.sum_prod_type]
  let f (x : Word n) := -log (prob hp hu lam n x) + log (g (extend lam n t x))
  have hid :
      1 - log (lam^m) + ∑ x, (coin n p hp hu).wt x * f x =
        ∑ i, ∑ x, ((coin m p hp hu).wt i * (coin n p hp hu).wt x) * (1-log (lam^m)+f x) := by
    simp only [mul_assoc,mul_add,sum_add_distrib,← mul_sum,← sum_mul,
      Tensor.Law.mass_one,one_mul]
  simp only [← mul_add, Fin.appendEquiv,Equiv.coe_fn_mk,left_append,append_wt]
  unfold f prob at hid
  rw [hid]
  exact sum_le_sum fun i _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (pointwise hp hu hl i x t g hg) (mul_nonneg (positive ..).le (positive ..).le)

end
end Astra.Overlap
#print axioms Astra.Overlap.finite_gain
