import Renyi.ONow

/-! # The grid distribution when a delayed digit is resampled -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square Square.Delay
noncomputable section
variable {Ω : Type} [Fintype Ω] {q B r : ℝ} {d : ℕ}
    {P : Law Ω} {X : Ω → ℝ} {J : Finset ℕ}

def moveOld (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x y : Ω) := B^(d+1)*(X y-X x)
def shiftOld (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x y : Ω) := ⌊moveOld B X d x y⌋

lemma given_eq {I : Type} (hp : P.Full) {f : Ω → I} {x y : Ω}
    (hw : 0 < (P.given f x).w y) : f y = f x := by
  by_contra h
  rw [P.given_w hp,ite_eq_right h,zero_div] at hw
  exact lt_irrefl _ hw

lemma old_width (hp : P.Full) (hJ : Delays B X J) (hb : 64 ≤ B)
    (hx : ∀ x, |X x| ≤ 1/512) (d : ℕ) (x y : Ω)
    (hy : 0 < (P.given (seen B X J d) x).w y) : |moveOld B X d x y| ≤ B/128 := by
  have h0 : 0 < B := by linarith
  rw [moveOld,pow_succ',abs_mul,abs_of_pos (by positivity : 0 < B*B^d),mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left (diameter hJ (by linarith) hx (given_eq hp hy)) h0.le]

lemma old_mass (hp : P.Full) (hb : 1 < B) (hr : 0 < r) (hd : 0 < d) (x : Ω) (K : ℕ)
    (v : ℤ) :
    batch (P.given (seen B X J d) x) (shiftOld B X d x)
      (fun y => flag (marked P B X J r K d y)) v ≤ 259*r := by
  let Q := P.given (seen B X J d) x
  let U := univ.filter (fun y => shiftOld B X d x y = v)
  let s := U.image (label B X d)
  have h1 : (s.card:ℝ) ≤ 259 := by
    refine (neighbors (z := 128*(B^(d+1)*X x+v)) (by norm_num : (0:ℝ) ≤ 129)
      (fun i hi => ?_)).trans (by norm_num)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    have he := abs_le.mp (round_err (moveOld B X d x y))
    have he' := (mem_filter.mp hy).2
    unfold shiftOld at he'
    rw [he'] at he
    unfold moveOld at he
    have hh := abs_le.mp (round_err (128*(B^(d+1)*X y)))
    rw [label,abs_le]
    constructor <;> linarith
  let f := fun i y => flag (release P B X J r d y ∧ label B X d y = i)
  have hu (i) : Q.E (f i) ≤ r := by
    have he := given_label P (X := X) (J := J) (d := d) hp x hb hr i
    rw [Delay.threshold,ite_eq_right hd.ne',mul_one] at he
    exact he
  calc
    _ ≤ Q.E (fun y => ∑ i ∈ s, f i y) := by
      apply Q.mono
      intro y
      simp only [marked,ite_eq_right hd.ne',← flag_and]
      by_cases h : shiftOld B X d x y = v
      · have hi := mem_image_of_mem (label B X d) (show y ∈ U from mem_filter.mpr ⟨mem_univ y,h⟩)
        refine le_trans ?_ (single_le_sum (f := fun i => f i y) (fun _ _ => flag_nonneg _) hi)
        exact flag_mono fun he => ⟨he.1,rfl⟩
      rw [flag_false (fun he => h he.2)]
      exact sum_nonneg fun _ _ => flag_nonneg _
    _ ≤ _ := by
      rw [Q.sumE s f]
      refine (sum_le_card_nsmul s _ r (fun i _ => hu i)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h1 hr.le

def together (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) (w : Ω × Ω) :=
  digit B X w.2 + shiftOld B X d x w.1

lemma together_batch (Q P : Law Ω) (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) (F : Ω → ℝ) :
    batch (Q.prod P) (together B X d x) (fun w => F w.1) =
    shade Q F (shiftOld B X d x) (hist P (digit B X)) := by
  ext i
  rw [batch,Law.prod_E,shade]
  simp only [Law.mul,hist,Law.pr,together,eq_sub_iff_add_eq]

lemma together_hist (Q P : Law Ω) (B : ℝ) (X : Ω → ℝ) (d : ℕ) (x : Ω) :
    hist (Q.prod P) (together B X d x) =
    blur Q (shiftOld B X d x) (hist P (digit B X)) := by
  ext i
  rw [hist,Law.pr,Law.prod_E,blur]
  simp only [hist,Law.pr,together,eq_sub_iff_add_eq]

end
end Astra.Orders
