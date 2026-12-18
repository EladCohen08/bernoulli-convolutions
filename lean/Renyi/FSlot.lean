import Renyi.FBonus

/-! # Recentering within a single unit interval -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
noncomputable section

def toward (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋
lemma toward_error (x : ℝ) : |x-(toward x:ℝ)| ≤ 1 := by
  unfold toward
  split
  · exact round_err x
  rw [Int.cast_neg,← neg_sub_neg,neg_neg,abs_sub_comm]
  exact round_err (-x)
lemma toward_size (x : ℝ) : |(toward x:ℝ)| ≤ |x| := by
  have he (y : ℝ) (hy : 0 ≤ y) : |(⌊y⌋:ℝ)| ≤ |y| := by
    rw [abs_of_nonneg hy,abs_of_nonneg (show (0:ℝ) ≤ ⌊y⌋ by exact_mod_cast (Int.floor_nonneg.mpr hy))]
    exact Int.floor_le _
  unfold toward
  split
  next h => exact he x h
  next h =>
    rw [Int.cast_neg,abs_neg]
    simpa only [abs_neg] using he (-x) (by linarith)

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {q a B : ℝ} {Z F : Ω → ℝ} {T : Ω → Prop}
def centerAt (B : ℝ) (i : ℤ) := B*((i:ℝ)+1/2)
def localOld (B : ℝ) (Z : Ω → ℝ) (i : ℤ) (x : Ω) := toward (B*Z x - centerAt B i)
def part (F Z : Ω → ℝ) (i : ℤ) (x : Ω) := F x * flag (⌊Z x⌋ = i)
def around (P : Law Ω) (B : ℝ) (Z F : Ω → ℝ) (i : ℤ) :=
  P.E (fun x => F x * flag (|B*Z x-centerAt B i| ≤ 3*B))

omit [Fintype Ω] in
lemma part_nonneg (hf : ∀ x, 0 ≤ F x) (i : ℤ) (x : Ω) : 0 ≤ part F Z i x :=
  mul_nonneg (hf x) (flag_nonneg _)

omit [Fintype Ω] in
lemma in_slot (hb : 0 < B) (x : ℝ) : |B*x-centerAt B ⌊x⌋| ≤ B/2 := by
  rw [centerAt,← mul_sub,abs_mul,abs_of_pos hb,show B/2 = B*(1/2) by ring]
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply abs_le.mpr
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

lemma around_bound (hb : 0 < B) (hq : 1 < q)
    (hf : ∀ x, 0 ≤ F x) (ha : Budget q (batch P (fun x => ⌊Z x⌋) F) a) :
    Budget q (around P B Z F) ((9:ℝ)^q*a) := by
  rw [show (9:ℝ) = 2*((4:ℕ):ℝ)+1 by norm_num]
  refine thicken hq ha (batch_nn P _ hf)
    (fun _ => P.nonneg fun x => mul_nonneg (hf x) (flag_nonneg _)) 4 ?_
  intro i
  unfold batch
  rw [← P.sumE]
  apply P.mono
  intro x
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hf x)
  by_cases he : |B*Z x-centerAt B i| ≤ 3*B
  · have h1 : |Z x-((i:ℝ)+1/2)| ≤ 3 := by
      rw [centerAt,← mul_sub,abs_mul,abs_of_pos hb,mul_comm 3] at he
      exact le_of_mul_le_mul_left he hb
    have h2 : |(⌊Z x⌋:ℝ)-i| ≤ 4 := by
      apply abs_le.mpr
      constructor <;> linarith [Int.floor_le (Z x),Int.lt_floor_add_one (Z x),
        (abs_le.mp h1).1,(abs_le.mp h1).2]
    have h3 : |⌊Z x⌋-i| ≤ ((4:ℕ):ℤ) := by exact_mod_cast h2
    refine (flag_one _).trans (le_trans ?_ (single_le_sum
      (f := fun j => flag (⌊Z x⌋ = i+j)) (fun _ _ => flag_nonneg _) (mem_Icc.mpr (abs_le.mp h3))))
    simp
  rw [flag_false he]
  exact sum_nonneg fun _ _ => flag_nonneg _

lemma part_le (hb : 0 < B) (hf : ∀ x, 0 ≤ F x) (i : ℤ) :
    P.E (part F Z i) ≤ around P B Z F i := by
  apply P.mono
  intro x
  refine mul_le_mul_of_nonneg_left (flag_mono ?_) (hf x)
  intro he
  rw [← he]
  exact (in_slot hb (Z x)).trans (by linarith)

lemma local_size (hb : 0 < B) {i : ℤ} (x : Ω)
    (hx : 0 < P.w x * part F Z i x) : |(localOld B Z i x:ℝ)| ≤ B/2 := by
  have hi : ⌊Z x⌋ = i := by
    by_contra hn
    simp [part,hn] at hx
  subst i
  exact (toward_size _).trans (in_slot hb _)

lemma local_mass (hf : ∀ x, 0 ≤ F x)
    (h : ∀ z, P.E (fun x => F x * flag (T x)*flag (|B*Z x-z| ≤ 1)) ≤
      a*P.E (fun x => F x*flag (|B*Z x-z| ≤ 2*B)))
    (i v : ℤ) : batch P (localOld B Z i) (fun x => part F Z i x * flag (T x)) v ≤
      a * P.E (fun x => F x * flag (|B*Z x-(centerAt B i+v)| ≤ 2*B)) := by
  refine le_trans ?_ (h _)
  apply P.mono
  intro x
  have he : part F Z i x ≤ F x := mul_le_of_le_one_right (hf _) (flag_one _)
  refine mul_le_mul (mul_le_mul_of_nonneg_right he (flag_nonneg _)) (flag_mono ?_)
    (flag_nonneg _) (mul_nonneg (hf _) (flag_nonneg _))
  intro hv
  rw [← hv,← sub_sub]
  exact toward_error _

lemma local_atom (hb : 0 < B) (hf : ∀ x, 0 ≤ F x) (ha : 0 ≤ a)
    (h : ∀ z, P.E (fun x => F x * flag (T x)*flag (|B*Z x-z| ≤ 1)) ≤
      a*P.E (fun x => F x*flag (|B*Z x-z| ≤ 2*B)))
    (i v : ℤ) : batch P (localOld B Z i) (fun x => part F Z i x * flag (T x)) v ≤
      a * around P B Z F i := by
  by_cases hv : |(v:ℝ)| ≤ B/2
  · refine (local_mass hf h i v).trans (mul_le_mul_of_nonneg_left ?_ ha)
    apply P.mono
    intro x
    apply mul_le_mul_of_nonneg_left _ (hf x)
    refine flag_mono fun hx => ?_
    have he := abs_sub_le (B*Z x) (centerAt B i + v) (centerAt B i)
    rw [add_sub_cancel_left] at he
    linarith
  have hh : 0 ≤ around P B Z F i := P.nonneg fun x => mul_nonneg (hf _) (flag_nonneg _)
  refine le_trans ?_ (mul_nonneg ha hh)
  apply P.le
  intro x
  by_cases hi : ⌊Z x⌋ = i
  · have hn : localOld B Z i x ≠ v := by
      intro he
      apply hv
      rw [← he,← hi]
      exact (toward_size _).trans (in_slot hb _)
    simp [hn]
  simp [part,hi]

end
end Astra.Free
