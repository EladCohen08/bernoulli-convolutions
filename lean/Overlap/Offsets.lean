import Mathlib

/-! # Bounded conjugate offsets and a two-step walk

An offset is a pair of evaluations of a finite signed word, with
positive powers only. The open interval is important throughout.
We prove unboundedness by walking with steps r and -a*r and comparing
their images. No density theorem for the spectrum is used. -/
open Filter Topology
namespace Astra.Overlap
noncomputable section

inductive Offset (a : ℝ) (z : ℂ) : ℝ → ℂ → Prop
  | zero : Offset a z 0 0
  | step {x w} (h : Offset a z x w) (i j : ℝ)
      (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
      Offset a z (a * (x + i - j)) (z * (w + i - j))

namespace Offset
variable {a B x y r : ℝ} {z w s : ℂ}
lemma neg (h : Offset a z x w) : Offset a z (-x) (-w) := by
  induction h with
  | zero => simpa using (zero (a := a) (z := z))
  | @step x w h i j hi hj ih =>
    convert ih.step j i hj hi using 1 <;> ring

lemma scale (h : Offset a z x w) : Offset a z (a*x) (z*w) := by
  simpa using h.step 0 0 (.inl rfl) (.inl rfl)

private def bit (x : ℝ) : ℝ := if x ≤ 1 then 0 else 1
private lemma bit_cases (x : ℝ) : bit x = 0 ∨ bit x = 1 := by
  unfold bit
  split <;> simp

private def nextPt (a x : ℝ) := a * (x - bit x)
private lemma maps (ha : 1 < a) (hb : a < B) (he : a*(B-1) = B)
    (hx : x ∈ Set.Ioo 0 B) : nextPt a x ∈ Set.Ioo 0 B := by
  obtain ⟨hx,hx'⟩ := hx
  unfold nextPt bit
  split <;> constructor <;> nlinarith

private def approx (a : ℝ) (z : ℂ) : ℕ → ℝ → ℂ
  | 0, _ => 0
  | n+1, x => bit x + z⁻¹ * approx a z n (nextPt a x)

private lemma bounded (hz : 1 < ‖z‖) (a x : ℝ) (n : ℕ) :
    ‖approx a z n x‖ ≤ ‖z‖ / (‖z‖ - 1) := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hd : 0 < ‖z‖ - 1 := by linarith
  induction n generalizing x with
  | zero => simp only [approx,norm_zero]; positivity
  | succ n ih =>
    rw [approx]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_inv]
    have h : ‖(bit x : ℂ)‖ ≤ 1 := by rcases bit_cases x with h|h <;> simp [h]
    refine (add_le_add h (mul_le_mul_of_nonneg_left (ih _) (by positivity))).trans_eq ?_
    field_simp
    ring

private def Rel (a : ℝ) (z : ℂ) (x y : ℝ) (w : ℂ) :=
  Tendsto (fun n => approx a z n y - approx a z n x) atTop (𝓝 w)

private lemma rel_bound (hz : 1 < ‖z‖) (h : Rel a z x y w) :
    ‖w‖ ≤ 2 * (‖z‖ / (‖z‖ - 1)) := by
  unfold Rel at h
  apply le_of_tendsto h.norm
  filter_upwards with n
  exact (norm_sub_le ..).trans ((add_le_add (bounded hz a y n) (bounded hz a x n)).trans_eq
    (two_mul _).symm)

private lemma chain {u : ℝ} (h : Rel a z x y w) (k : Rel a z y u s) :
    Rel a z x u (w+s) := by
  unfold Rel at *
  simpa only [sub_add_sub_cancel'] using h.add k

private lemma realize (ha : 1 < a) (hb : a < B) (he : a*(B-1) = B)
    (hz : 1 < ‖z‖) (C : ℝ) (hc : ∀ t v, Offset a z t v → |t| < B → ‖v‖ ≤ C)
    (hx : x ∈ Set.Ioo 0 B) (hy : y ∈ Set.Ioo 0 B) (h : Offset a z (y-x) w) :
    Rel a z x y w := by
  have hz0 : 0 < ‖z‖ := by linarith
  have hz' := norm_pos_iff.mp hz0
  have err (n : ℕ) : ‖approx a z n y - approx a z n x - w‖ ≤ ‖z‖⁻¹ ^ n * C := by
    induction n generalizing x y w with
    | zero =>
      simp only [approx,sub_zero,zero_sub,norm_neg,pow_zero,one_mul]
      exact hc _ _ h (abs_lt.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]))
    | succ n ih =>
      have h' : Offset a z (nextPt a y - nextPt a x) (z * (w + bit x - bit y)) := by
        convert h.step (bit x) (bit y) (bit_cases _) (bit_cases _) using 1
        unfold nextPt
        ring
      specialize ih (maps ha hb he hx) (maps ha hb he hy) h'
      rw [approx, approx, show (bit y : ℂ) + z⁻¹ * approx a z n (nextPt a y) -
          (bit x + z⁻¹ * approx a z n (nextPt a x)) - w =
          z⁻¹ * (approx a z n (nextPt a y) - approx a z n (nextPt a x) -
            z * (w + bit x - bit y)) by field_simp; ring,
        norm_mul,norm_inv,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) err ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ ‖z‖⁻¹)
    (inv_lt_one_of_one_lt₀ hz)).mul_const C

/-- A bounded walk with steps r and -a*r. In the second coordinate both
steps have the same drift after subtracting the correct linear function. -/
theorem walk (ha : 1 < a) (hb : a < B) (he : a*(B-1) = B)
    (hz : 1 < ‖z‖) (hne : z ≠ (a : ℂ))
    (hr : 0 < r) (hr' : r + a*r < B) (hs : s ≠ 0) (hoff : Offset a z r s) (C : ℝ) :
    ∃ t v, Offset a z t v ∧ |t| < B ∧ C < ‖v‖ := by
  by_contra! hc
  let b := (B - (r + a*r))/2
  have hb0 : 0 < b := by unfold b; linarith
  have hb1 : b + (r + a*r) < B := by unfold b; linarith
  have ha0 : 0 < a := by linarith
  have har : 0 < a*r := by positivity
  let d := (s + z*s) / ((r:ℂ) + a*r)
  let δ := s - r*d
  have hd : ((r:ℂ) + a*r)*d = s + z*s := by
    have h : (r:ℂ) + a*r ≠ 0 := by exact_mod_cast (by positivity : r+a*r ≠ 0)
    exact mul_div_cancel₀ _ h
  have hδ : δ ≠ 0 := by
    intro e
    apply hne
    apply mul_right_cancel₀ hs
    unfold δ at e
    linear_combination -hd - (1+(a:ℂ))*e
  have hw (n : ℕ) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ r+a*r ∧
      Rel a z b (b+x) (n*δ + x*d) := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, by positivity, ?_⟩
      simp [Rel]
    | succ n ih =>
      obtain ⟨x,hx,hx',h⟩ := ih
      have hxy : b+x ∈ Set.Ioo 0 B := ⟨by linarith,by linarith⟩
      by_cases hx0 : x ≤ a*r
      · refine ⟨x+r, by linarith, by linarith, ?_⟩
        have hy : b+(x+r) ∈ Set.Ioo 0 B := ⟨by linarith,by linarith⟩
        have h' := realize ha hb he hz C hc hxy hy
          (show Offset a z (b+(x+r)-(b+x)) s by ring_nf; exact hoff)
        convert chain h h' using 1
        push_cast
        unfold δ
        ring
      · refine ⟨x-a*r, by linarith, by linarith, ?_⟩
        have hy : b+(x-a*r) ∈ Set.Ioo 0 B := ⟨by linarith,by linarith⟩
        have h' := realize ha hb he hz C hc hxy hy
          (show Offset a z (b+(x-a*r)-(b+x)) (-(z*s)) by
            rw [show b+(x-a*r)-(b+x) = -(a*r) by ring]; exact hoff.scale.neg)
        convert chain h h' using 1
        push_cast
        unfold δ
        linear_combination -hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((2 * (‖z‖ / (‖z‖ - 1)) + (r+a*r)*‖d‖) / ‖δ‖)
  obtain ⟨x,hx,hx',h⟩ := hw n
  rw [div_lt_iff₀ (norm_pos_iff.mpr hδ)] at hn
  apply hn.not_ge
  calc
    _ = ‖(n:ℂ)*δ + x*d - x*d‖ := by simp
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add (rel_bound hz h) (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right hx' (norm_nonneg d)))

end Offset
end
end Astra.Overlap
#print axioms Astra.Overlap.Offset.walk
