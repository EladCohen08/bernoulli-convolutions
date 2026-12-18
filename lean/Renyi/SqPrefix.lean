import Renyi.SqFlatten

/-! # Restricting a random difference to the part that can still cancel the tail -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β : ℝ} {k : ℝ → ℝ} {n N : ℕ}
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {P : Law Ω} {Q : Law Γ}
variable {X : Ω → ℝ} {Y : Γ → ℝ}

def gateF (X : Ω → ℝ) (x : Ω) := flag (|X x| ≤ 1/4)
def magnify (β : ℝ) (n : ℕ) (X : Ω → ℝ) (z : ℝ) := fun x => β^n * (X x-z)
def splice (β : ℝ) (n : ℕ) (X : Ω → ℝ) (Y : Γ → ℝ) (w : Ω × Γ) :=
  X w.1 + β⁻¹^n * Y w.2

omit [Fintype Ω] in
lemma gateF_support (X : Ω → ℝ) (x : Ω) (hx : 0 < gateF X x) : |X x| ≤ 1/2 := by
  by_cases h : |X x| ≤ 1/4
  · linarith
  rw [gateF,flag_false h] at hx; exact False.elim (lt_irrefl _ hx)

lemma gateF_mass (h : Realizes β k n P X) (hb : 1 < β) (z : ℝ) :
    P.E (gateF (magnify β n X z)) ≤ 2 * mass β k n / β^n := by
  have h0 : 0 < β := by linarith
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (h.gate hb z)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply P.mono
  intro x
  exact flag_mono (by
    simp only [magnify,abs_mul,abs_of_pos (pow_pos h0 n)]
    intro e; linarith)

lemma gateF_small (h0 : 0 < β) (z : ℝ) {r : ℝ}
    (hf : ∀ w, smallPr P X (β^(n+N)) w ≤ r) :
    P.Small (gateF (magnify β n X z)) (magnify β n X z) (β^N) r := by
  intro w
  refine le_trans ?_ (hf (z+w/β^n))
  apply P.mono
  intro x
  refine (mul_le_of_le_one_left (flag_nonneg _) (flag_one _)).trans_eq ?_
  have he : β^N * |magnify β n X z x-w| = β^(n+N) * |X x-(z+w/β^n)| := by
    rw [pow_add,mul_comm (β^n),mul_assoc]
    have hh : β^n * |X x-(z+w/β^n)| = |magnify β n X z x-w| := by
      nth_rw 1 [← abs_of_pos (pow_pos h0 n)]
      rw [← abs_mul,← sub_sub,mul_sub,mul_div_cancel₀ _ (by positivity)]
      rfl
    rw [hh]
  rw [he]

lemma gateF_splice (hb : 1 < β) (hy : Realizes β k N Q Y)
    (P : Law Ω) (X : Ω → ℝ) (n : ℕ) (z : ℝ) :
    smallPr (P.prod Q) (splice β n X Y) (β^(n+N)) z =
    (P.prod Q).closeMass (fun w => gateF (magnify β n X z) w.1)
      (fun w => magnify β n X z w.1 + Y w.2) (β^N) 0 := by
  have h0 : 0 < β := by linarith
  apply Law.cong
  intro w
  have he : β^(n+N)*|splice β n X Y w-z| = β^N*|magnify β n X z w.1 + Y w.2| := by
    rw [pow_add,mul_comm (β^n),mul_assoc]
    nth_rw 1 [← abs_of_pos (pow_pos h0 n)]
    rw [← abs_mul,splice,magnify,inv_pow]
    congr 2
    field_simp
    ring
  simp only [he,sub_zero]
  by_cases h : β^N * |magnify β n X z w.1 + Y w.2| ≤ 1/8
  · have he' := le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hb.le (n := N))
      |>.trans h
    have hx : |magnify β n X z w.1| ≤ 1/4 := by
      have hh := abs_sub_le (magnify β n X z w.1) (magnify β n X z w.1 + Y w.2) 0
      rw [sub_zero,sub_zero,sub_add_cancel_left,abs_neg] at hh
      linarith [hy.support w.2]
    rw [gateF,flag_true hx,one_mul]
  rw [flag_false h,mul_zero]

lemma tail_average (hb : 1 < β) (h0 : 0 < β) (hy : Realizes β k N Q Y)
    (P : Law Ω) (X F : Ω → ℝ) (hf : ∀ x, 0 ≤ F x) :
    β^N * (P.prod Q).closeMass (fun w => F w.1) (fun w => X w.1+Y w.2) (β^N) 0 ≤
    2 * mass β k N * average h0 k N P F X := by
  let f := fun i : ℤ => score β k N i * |P.wave F X i|
  have hh (i : ℤ) : (P.prod Q).wave (fun w => F w.1) (fun w => X w.1+Y w.2) i ≤ f i := by
    rw [Law.wave,Law.prod_E]
    simp only [mul_add,cos_add,Q.mul,Q.sub,hy.real,hy.imag,mul_zero,sub_zero,
      ← mul_assoc,P.mul']
    unfold f
    rw [mul_comm (score _ _ _ _)]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (score_pos ..).le
  have hu : average h0 k N P F X = (∑ i ∈ frame (β^N), f i) / mass β k N :=
    grid_E (s := frame (β^N)) (w := score β k N) (mass_pos h0 k N)
      (score_pos β k N) (fun i => |P.wave F X i|)
  rw [hu,mul_assoc,mul_div_cancel₀ _ (mass_pos h0 k N).ne']
  exact Law.lower_window _ (one_le_pow₀ hb.le) (fun _ => hf _) f
    (fun _ => mul_nonneg (score_pos ..).le (abs_nonneg _)) hh

end
end Astra.Square
