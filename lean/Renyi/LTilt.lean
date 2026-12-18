import Renyi.LVariational

/-! # Tilting by a power of the exact atom mass -/
open Real Finset
open scoped Classical
namespace Astra.Low
open Square Orders
noncomputable section

variable {Ω I : Type} [Fintype Ω] {P : Law Ω}
    (hp : P.Full) (c : Ω → I) (q : ℝ)

def tilt (hp : P.Full) (c : Ω → I) (q : ℝ) : Law Ω where
  w x := P.w x * P.cell c x ^ (q-1) / en P c q
  pos x := (div_pos (mul_pos (hp x) (rpow_pos_of_pos (P.cell_pos hp c x) _))
    (en_pos P c q)).le
  total := by
    rw [← sum_div]
    change P.E _ / en P c q = 1
    rw [← en_full hp,div_self (en_pos P c q).ne']

lemma tilt_full : (tilt hp c q).Full :=
  fun x => div_pos (mul_pos (hp x) (rpow_pos_of_pos (P.cell_pos hp c x) _)) (en_pos P c q)

lemma tilt_cell (x : Ω) :
    (tilt hp c q).cell c x = P.cell c x ^ q / en P c q := by
  have he : ∑ y, (if c y = c x then (tilt hp c q).w y else 0) =
      (∑ y, if c y = c x then P.w y else 0) * P.cell c x ^ (q-1) / en P c q := by
    rw [sum_mul,sum_div]
    apply sum_congr rfl
    intro y _
    split
    · rename_i h
      simp only [tilt,P.cell_congr h]
    simp
  unfold Law.cell Information.mass
  rw [he]
  change P.cell c x * _ / _ = P.cell c x ^ q / _
  rw [mul_comm,← rpow_add_one (P.cell_pos hp c x).ne',sub_add_cancel]

lemma tilt_info (x : Ω) :
    (tilt hp c q).info c x = q * P.info c x + log (en P c q) := by
  rw [Law.info,tilt_cell,log_div (rpow_pos_of_pos (P.cell_pos hp c x) _).ne'
    (en_pos P c q).ne',log_rpow (P.cell_pos hp c x),Law.info]
  ring

lemma tilt_cost (x : Ω) :
    log ((tilt hp c q).w x / P.w x) = (1-q)*P.info c x - log (en P c q) := by
  change log (P.w x * _ / _ / P.w x) = _
  rw [div_right_comm,mul_div_cancel_left₀ _ (hp x).ne',
    log_div (rpow_pos_of_pos (P.cell_pos hp c x) _).ne' (en_pos P c q).ne',
    log_rpow (P.cell_pos hp c x),Law.info]
  ring

theorem tilt_eq : (1-q)*(tilt hp c q).H c - q * cost (tilt hp c q) P = log (en P c q) := by
  rw [Law.H,funext (tilt_info hp c q)]
  simp only [cost,tilt_cost,Law.add,Law.sub,Law.mul,Law.const]
  ring

lemma tilt_at_zero : (tilt hp c 0).H c = log (en P c 0) := by
  simpa using tilt_eq hp c 0

lemma tilt_at_one : tilt hp c 1 = P := by
  have h : en P c 1 = 1 := by simpa [en] using hist_one P c
  cases P
  simp [tilt,h]

include hp in
lemma continuous_en : Continuous (en P c) := by
  apply continuous_finsetSum
  intro i hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  rw [hist_eq]
  exact continuous_const.rpow continuous_id (fun _ => Or.inl (P.cell_pos hp c x).ne')

lemma continuous_H : Continuous (fun q : ℝ => (tilt hp c q).H c) := by
  have he := continuous_en hp c
  have hz : ∀ q, en P c q ≠ 0 := fun q => (en_pos P c q).ne'
  simp only [Law.H,Law.E,tilt_info]
  apply continuous_finsetSum
  intro x _
  have hx := (P.cell_pos hp c x).ne'
  have hh : Continuous (fun q => P.cell c x ^ (q-(1:ℝ))) :=
    continuous_const.rpow (continuous_id.sub continuous_const) (fun _ => Or.inl hx)
  exact ((continuous_const.mul hh).div he hz).mul
    ((continuous_id.mul continuous_const).add (he.log hz))

end
end Astra.Low
