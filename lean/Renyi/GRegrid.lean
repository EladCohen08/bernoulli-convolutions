import Renyi.FRate
import Renyi.GImprove

/-! # Moment bounds on finer grids and sums -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {P : Law Ω} {Q : Law Γ}
    {q a b : ℝ}

lemma batch_one (P : Law Ω) (c : Ω → ℤ) : batch P c (fun _ => 1) = hist P c := by
  ext i; simp [batch,hist,Law.pr]

lemma regrid (hq : 1 < q) (X Y : Ω → ℝ)
    (h : Budget q (hist P (fun x => ⌊X x⌋)) a)
    (hb : 1 ≤ b) (z : ℝ) (he : ∀ x, Y x = z+b*X x) :
    Budget q (hist P (fun x => ⌊Y x⌋)) ((5:ℝ)^(q-1)*a) := by
  rw [← batch_one] at h ⊢
  exact Free.affine_budget hq (fun _ => zero_le_one) X Y h hb z he

lemma sum_regrid (hq : 1 < q) (X : Ω → ℝ) (Y : Γ → ℝ) (z : ℝ)
    (h : Budget q (blur P (fun x => ⌊X x⌋) (hist Q (fun y => ⌊Y y⌋))) a) :
    Budget q (hist (P.prod Q) (fun w => ⌊z+X w.1+Y w.2⌋)) ((5:ℝ)^(q-1)*a) := by
  let c (w : Ω × Γ) := ⌊X w.1⌋ + ⌊Y w.2⌋
  have hh : blur P (fun x => ⌊X x⌋) (hist Q (fun y => ⌊Y y⌋)) = hist (P.prod Q) c := by
    ext i
    simp only [blur,hist,Law.pr,Law.prod_E,c,eq_sub_iff_add_eq']
  rw [hh,← batch_one] at h
  rw [← batch_one,show (5:ℝ) = 2*2+1 by norm_num]
  refine Free.move_budget hq (fun _ => zero_le_one) h (z := fun i => i-z) (by norm_num) ?_
  rintro ⟨x,y⟩
  simp only [c,Int.cast_add]
  rw [abs_le]
  constructor
  all_goals linarith [Int.floor_le (X x), Int.lt_floor_add_one (X x),Int.floor_le (Y y),
    Int.lt_floor_add_one (Y y),Int.floor_le (z+X x+Y y),Int.lt_floor_add_one (z+X x+Y y)]

end
end Astra.Resolution
