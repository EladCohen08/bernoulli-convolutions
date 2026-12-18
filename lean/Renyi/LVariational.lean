import Renyi.TransLists
import Renyi.Public

/-! # Variational inequalities for moments of finite observations -/
open Real Finset
open scoped Classical
namespace Astra.Low
open Square Orders
noncomputable section

variable {Ω I : Type} [Fintype Ω] {P R : Law Ω} {q : ℝ}

def cost (R P : Law Ω) := R.E (fun x => log (R.w x / P.w x))

def observedCost (R P : Law Ω) (c : Ω → I) :=
  R.E (fun x => log (R.cell c x / P.cell c x))

lemma change_law (hR : R.Full) (P : Law Ω) (f : Ω → ℝ) :
    R.E (fun x => P.w x/R.w x * f x) = P.E f := by
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc,mul_div_cancel₀ _ (hR x).ne']

lemma jensen_log (R : Law Ω) {f : Ω → ℝ} (h : ∀ x, 0 < f x)
    {z : ℝ} (hz : 0 < z) (he : R.E f ≤ z) : R.E (fun x => log (f x)) ≤ log z := by
  have hh := R.mono (f := fun x => log (f x)-log z) (g := fun x => f x / z - 1)
    (fun x => by rw [← log_div (h x).ne' hz.ne']; exact log_le_sub_one_of_pos (by have := h x; positivity))
  rw [R.sub,R.const,R.sub,R.const,R.div] at hh
  linarith only [hh,(div_le_one hz).mpr he]

lemma cost_nonneg (hR : R.Full) (hp : P.Full) : 0 ≤ cost R P := by
  have he := change_law hR P (fun _ => 1)
  simp only [mul_one,Law.const] at he
  have h := jensen_log R (fun x => div_pos (hp x) (hR x)) zero_lt_one he.le
  have ht := R.cong (f := fun x => log (R.w x/P.w x)) (g := fun x => 0-log (P.w x/R.w x))
    (fun x => by rw [log_div (hR x).ne' (hp x).ne',log_div (hp x).ne' (hR x).ne']; ring)
  rw [cost,ht,R.sub,R.const]
  rwa [log_one,← sub_nonneg] at h

lemma combine_cells (hp : P.Full) (c : Ω → I) (f : I → ℝ) :
    P.E (fun x => f (c x) / P.cell c x) = ∑ i ∈ univ.image c, f i := by
  have he := hist_sum P c (fun i => f i / hist P c i)
  simp only [hist_eq] at he
  rw [← he]
  apply sum_congr rfl
  intro i hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  rw [hist_eq,mul_div_cancel₀ _ (P.cell_pos hp c x).ne']

lemma data_processing (hR : R.Full) (hp : P.Full) (c : Ω → I) :
    observedCost R P c ≤ cost R P := by
  have he : R.E (fun x => P.w x/R.w x * (R.cell c x/P.cell c x)) = 1 := by
    rw [change_law hR]
    have hh := combine_cells hp c (hist R c)
    simp only [hist_eq,hist_one] at hh
    exact hh
  have h := jensen_log R (f := fun x => P.w x/R.w x * (R.cell c x/P.cell c x))
    (fun x => mul_pos (div_pos (hp x) (hR x))
      (div_pos (R.cell_pos hR c x) (P.cell_pos hp c x))) zero_lt_one he.le
  have hh (x : Ω) : log (P.w x/R.w x * (R.cell c x/P.cell c x)) =
      log (R.cell c x/P.cell c x) - log (R.w x/P.w x) := by
    rw [log_mul (div_pos (hp x) (hR x)).ne'
      (div_pos (R.cell_pos hR c x) (P.cell_pos hp c x)).ne',
      log_div (hp x).ne' (hR x).ne',log_div (hR x).ne' (hp x).ne']
    ring
  simp only [hh,Law.sub,log_one,sub_nonpos] at h
  exact h

lemma en_full (hp : P.Full) (c : Ω → I) (q : ℝ) :
    en P c q = P.E (fun x => P.cell c x ^ (q-1)) := by
  have he := combine_cells hp c (fun i => hist P c i ^ q)
  simp only [hist_eq] at he
  rw [en,← he]
  apply P.cong
  intro x
  rw [rpow_sub (P.cell_pos hp c x),rpow_one]

lemma variational (hR : R.Full) (hp : P.Full) (c : Ω → I) (hq : 0 ≤ q) :
    (1-q) * R.H c - q * cost R P ≤ log (en P c q) := by
  have he := combine_cells hR c (fun i => hist P c i ^ q)
  simp only [hist_eq] at he
  have h := jensen_log R (f := fun x => P.cell c x ^ q / R.cell c x)
    (fun x => div_pos (rpow_pos_of_pos (P.cell_pos hp c x) _) (R.cell_pos hR c x))
    (en_pos P c q) he.le
  have hh (x : Ω) : log (P.cell c x ^ q / R.cell c x) =
      (1-q)*R.info c x - q * log (R.cell c x / P.cell c x) := by
    rw [log_div (rpow_pos_of_pos (P.cell_pos hp c x) _).ne' (R.cell_pos hR c x).ne',
      log_rpow (P.cell_pos hp c x),log_div (R.cell_pos hR c x).ne' (P.cell_pos hp c x).ne',
      Law.info]
    ring
  simp only [hh,Law.sub,Law.mul] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (data_processing hR hp c) hq) _).trans h

end
end Astra.Low
