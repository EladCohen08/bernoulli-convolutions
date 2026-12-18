import Renyi.LProducts
import Renyi.LGrouping

/-! # Coarse moments under independent repetitions of a changed block law -/
open Real Finset
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {m : ℕ} {β q : ℝ} (C : Grouping A β⁻¹ m)
    {R : Law (Word α m)} (hr : R.Full)

def dilation := amp β*C.b / amp (β^m)

def origin (k r : ℕ) (x : Word α r) :=
  β^(m*k) * tip A β r x + β^(m*k) * (amp β * Orders.offset C k)

def observed (k r : ℕ) (z : Word α r × Word (Word α m) k) :=
  ⌊origin C k r z.1 + dilation C * tip C.A (β^m) k z.2⌋

omit [MeasurableSingletonClass α] in
lemma dilation_pos (hb : 1 < β) (hm : 0 < m) : 0 < dilation C :=
  div_pos (mul_pos (amp_pos hb) C.pos) (amp_pos (one_lt_pow₀ hb hm.ne'))

omit [MeasurableSingletonClass α] in
lemma observed_eq (hb : 1 < β) (hm : 0 < m) {k r : ℕ} (x : Word α r)
    (y : Word (Word α m) k) : observed C k r (x,y) =
      ⌊β^(m*k)*tip A β r x +
        β^(m*k)*(amp β*(Orders.offset C k + C.b*val C.A k (β⁻¹^m) y))⌋ := by
  have ht := amp_pos (one_lt_pow₀ hb hm.ne')
  simp only [observed,origin,dilation,tip,Orders.block,inv_pow,pow_mul]
  congr 1
  field_simp
  ring

theorem grouped_coarse (hb : 1 < β) (hm : 0 < m) (q : ℝ) (k r : ℕ) :
    coarse A β q (r+m*k) = en ((wordLaw A r).prod (wordLaw C.A k)) (observed C k r) q := by
  refine same_energy (Free.full_word A _) (Law.prod_full _ _
    (Free.full_word A _) (Free.full_word C.A _)) _ _ _ (fun g => ?_)
  rw [append_E,Law.prod_E]
  apply Law.cong
  intro x
  simp only [Orders.bin,append_tip A hb,observed_eq C hb hm]
  exact grouped_expectation C k
    (fun t => g ⌊β^(m*k) * tip A β r x + β^(m*k) * (amp β * t)⌋)

def gridCost := log (2*((dilation C)⁻¹+2)+1)

omit [MeasurableSingletonClass α] in
lemma projected_H (hb : 1 < β) (hm : 0 < m) (k r : ℕ) :
    meshH (reweight C hr) (β^m) k - gridCost C ≤
      ((wordLaw A r).prod (R.iid (Fin k))).H (observed C k r) := by
  have ht : (R.iid (Fin k)).Full := R.iid_full hr
  refine le_trans ?_ (Law.prod_H _ _ (Free.full_word A _) ht _)
  rw [← (wordLaw A r).const (meshH (reweight C hr) (β^m) k - gridCost C)]
  exact (wordLaw A r).mono fun x =>
    sub_le_iff_le_add.mpr (grid_entropy ht (tip C.A (β^m) k) (origin C k r x)
      (dilation_pos C hb hm))

include hr in
lemma projected_cost (k r : ℕ) :
    cost ((wordLaw A r).prod (R.iid (Fin k))) ((wordLaw A r).prod (wordLaw C.A k)) =
      k * cost R (wordLaw A m) := by
  rw [cost_prod (Free.full_word A r)]
  unfold wordLaw
  rw [grouped_weights]
  exact cost_iid hr (Free.full_word A m) k

theorem block_lower (hb : 1 < β) (hm : 0 < m) (hq : 0 ≤ q) (hu : q ≤ 1) (k r : ℕ) :
    (1-q)*(meshH (reweight C hr) (β^m) k - gridCost C) -
      q*(k * cost R (wordLaw A m)) ≤ log (coarse A β q (r+m*k)) := by
  rw [grouped_coarse C hb hm,← projected_cost C hr k r]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (projected_H C hr hb hm k r)
    (sub_nonneg.mpr hu)) le_rfl).trans (variational
      (Law.prod_full _ _ (Free.full_word A _) (R.iid_full hr))
      (Law.prod_full _ _ (Free.full_word A _) (Free.full_word C.A _)) _ hq)

end
end Astra.Low
