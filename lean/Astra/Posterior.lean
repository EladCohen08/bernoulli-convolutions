import Astra.Information

/-!
# Information from a sequence of nested observations

For finite probability spaces with positive weights, the posterior is
defined directly by Bayes' rule. Observation cells need no numbering and
the observations may depend on the level. Only refinement is required.
-/
open Finset Real
namespace Astra.Information
noncomputable section
open scoped Classical
variable {Ω α B : Type*} [Fintype Ω]

def mass (w : Ω → ℝ) (c : Ω → B) (x : Ω) :=
  ∑ y, if c y = c x then w y else 0

def post (w : Ω → ℝ) (c : Ω → B) (d : Ω → α) (x : Ω) (a : α) :=
  (∑ y, if c y = c x then (if d y = a then w y else 0) else 0) / mass w c x

variable {w : Ω → ℝ}

lemma mass_pos (hw : ∀ x, 0 < w x) (c : Ω → B) (x : Ω) : 0 < mass w c x := by
  unfold mass
  apply sum_pos' (fun y _ => by split <;> [exact (hw y).le; exact le_rfl])
  exact ⟨x, mem_univ _, by simpa using hw x⟩

lemma post_eq {c : Ω → B} (w : Ω → ℝ) (d : Ω → α) {x y : Ω} (h : c x = c y) (a : α) :
    post w c d x a = post w c d y a := by simp only [post, mass, h]

lemma post_range (hw : ∀ x, 0 < w x) (c : Ω → B) (d : Ω → α) (x : Ω) (a : α) :
    post w c d x a ∈ Set.Icc (0 : ℝ) 1 := by
  have h := mass_pos hw c x
  unfold post
  constructor
  · apply div_nonneg _ h.le
    exact sum_nonneg fun y _ => by split_ifs <;> first | exact le_rfl | exact (hw y).le
  rw [div_le_one h]
  exact sum_le_sum fun y _ => by split_ifs <;> first | exact le_rfl | exact (hw y).le

lemma post_sum [Fintype α] (hw : ∀ x, 0 < w x) (c : Ω → B) (d : Ω → α) (x : Ω) :
    ∑ a, post w c d x a = 1 := by
  unfold post
  rw [← sum_div, sum_comm]
  refine (div_eq_one_iff_eq (mass_pos hw c x).ne').mpr ?_
  exact sum_congr rfl fun y _ => by by_cases h : c y = c x <;> simp [h]

/-- Conditional expectation tested against any variable constant on each cell. -/
theorem post_test (hw : ∀ x, 0 < w x) (c : Ω → B) (d : Ω → α) (a : α)
    (f : Ω → ℝ) (hf : ∀ x y, c x = c y → f x = f y) :
    ∑ x, w x * f x * post w c d x a =
      ∑ y, if d y = a then w y * f y else 0 := by
  unfold post
  simp_rw [sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hid (x : Ω) :
      w x * f x * ((if c y = c x then (if d y = a then w y else 0) else 0) / mass w c x)
        = (if c x = c y then w x else 0) *
          ((if d y = a then w y * f y else 0) / mass w c y) := by
    by_cases h : c y = c x
    · rw [ite_eq_left h, ite_eq_left h.symm, hf x y h.symm]
      simp only [mass, h]
      split <;> ring
    rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp
  simp_rw [hid]
  rw [← sum_mul]
  change mass w c y * (_ / mass w c y) = _
  exact mul_div_cancel₀ _ (mass_pos hw c y).ne'

/-- Total squared change in the log posterior at the sampled letter. -/
theorem sampled_budget [Fintype α] [Nonempty α] (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (c : ℕ → Ω → B) (d : Ω → α)
    (hnest : ∀ j x y, c (j+1) x = c (j+1) y → c j x = c j y) (n : ℕ) :
    ∑ j ∈ range n, ∑ x, w x *
      log (post w (c (j+1)) d x (d x) / post w (c j) d x (d x)) ^ 2 ≤
        (2 + log (Fintype.card α)) ^ 2 := by
  let P := fun j => post w (c j) d
  have tower (j : ℕ) (a : α) (f : ℝ → ℝ) :
      ∑ x, w x * f (P j x a) * (P (j+1) x a - P j x a) = 0 := by
    have h (x y) (e : c j x = c j y) : f (P j x a) = f (P j y a) :=
      congrArg f (post_eq w d e a)
    simp_rw [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr <| (post_test hw (c (j+1)) d a (fun x => f (P j x a))
      (fun x y e => h x y (hnest j x y e))).trans (post_test hw (c j) d a _ h).symm
  refine le_trans ?_ (posterior_budget w (fun x => (hw x).le) hs P
    (fun j => post_range hw (c j) d) (fun j => post_sum hw (c j) d) tower n)
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  let G := fun a x => log (P (j+1) x a / P j x a) ^ 2
  have he (a : α) :
      ∑ x, w x * (P (j+1) x a * G a x) =
        ∑ x, if d x = a then w x * G a x else 0 := by
    refine Eq.trans ?_ (post_test hw (c (j+1)) d a (G a) ?_)
    · exact sum_congr rfl fun x _ => by unfold P; ring
    · intro x y h
      unfold G P
      rw [post_eq w d h, post_eq w d (hnest j x y h)]
  change _ = ∑ a, ∑ x, w x * (P (j+1) x a * G a x)
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [G, P]

end
end Astra.Information
#print axioms Astra.Information.sampled_budget
