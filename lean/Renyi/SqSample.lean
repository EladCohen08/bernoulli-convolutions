import Renyi.SqPredictMass

/-! # Terminal mass and moment estimates for the distribution of a frequency -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β U K γ D : ℝ} {k : ℝ → ℝ} {l a n : ℕ}

abbrev Points (β : ℝ) (n : ℕ) := ↥(frame (β^n))
def sample (hb : 0 < β) (k : ℝ → ℝ) (n : ℕ) : Law (Points β n) :=
  gridLaw _ _ (mass_pos hb k n) (score_pos β k n)
def coord (β : ℝ) (n : ℕ) (x : Points β n) : ℝ := x.val
def unitX (β : ℝ) (n : ℕ) (x : Points β n) := coord β n x / β^n
lemma sample_full (hb : 0 < β) (k : ℝ → ℝ) (n : ℕ) :
    (sample hb k n).Full := grid_full _ _
lemma unitX_size (hb : 0 < β) (n : ℕ) (x : Points β n) : |unitX β n x| ≤ 1 := by
  rw [unitX,abs_div,abs_of_pos (pow_pos hb n),div_le_one (by positivity)]
  exact frame_mem.mp x.property
lemma coord_eq (hb : 0 < β) (n : ℕ) (x : Points β n) :
    β^n * unitX β n x = coord β n x := mul_div_cancel₀ _ (pow_pos hb n).ne'

lemma ticket_final (hb : 0 < β) (hl : Gentle β k K) (hK : 0 ≤ K)
    {c : ℕ → Points β (l*n) → ℤ} (ht : Tiles (β^l) (unitX β (l*n)) c)
    (x : Points β (l*n)) :
    mass β k (l*n) ≤ 7 * exp (K*3) * (sample hb k (l*n)).ticket β k l c n x := by
  let P := sample hb k (l*n)
  let s := univ.filter (fun y => c n y = c n x)
  have he (y : Points β (l*n)) (hy : y ∈ s) : |(y.val:ℝ) - (c n x:ℝ)| ≤ 3 := by
    have h := ht.close n y
    rw [← pow_mul,coord_eq hb,(mem_filter.mp hy).2] at h
    exact h
  have hs : (s.card:ℝ) ≤ 7 := by
    let I := Icc (c n x - 3) (c n x + 3)
    have h1 : s.image Subtype.val ⊆ I := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      have hh : |y.val - c n x| ≤ 3 := by exact_mod_cast he y hy
      rw [abs_le] at hh
      exact mem_Icc.mpr (by omega)
    have h2 := card_le_card h1
    rw [card_image_of_injective _ Subtype.val_injective] at h2
    unfold I at h2
    rw [Int.card_Icc] at h2
    exact_mod_cast (by omega : s.card ≤ 7)
  have hm := mass_pos hb k (l*n)
  have hp := sample_full hb k (l*n)
  have hh : P.cell (c n) x * mass β k (l*n) ≤
      7 * exp (K*3) * score β k (l*n) (c n x) := by
    rw [← P.cell_sum,sum_mul]
    have h1 (y : Points β (l*n)) (hy : y ∈ s) :
        P.w y * mass β k (l*n) ≤ exp (K*3) * score β k (l*n) (c n x) := by
      change score β k (l*n) y.val / mass β k (l*n) * _ ≤ _
      rw [div_mul_cancel₀ _ hm.ne']
      exact score_compare hl _ hK (he y hy)
    have es : @filter _ (fun y => c n y = c n x) (fun _ => Classical.propDecidable _) univ = s := by
      ext; simp [s]
    rw [es]
    refine (sum_le_sum (s := s) h1).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (7:ℝ)]
    exact mul_le_mul_of_nonneg_right hs (mul_pos (exp_pos _) (score_pos ..)).le
  rw [Law.ticket,← mul_div_assoc,le_div_iff₀ (P.cell_pos hp _ _),mul_comm]
  exact hh

def excess (γ D : ℝ) (β : ℝ) (k : ℝ → ℝ) :=
  (∀ n : ℕ, γ*n ≤ log (mass β k n) + D)

lemma aim_moment (hb : 1 < β) (h0 : 0 < β) (hn : ∀ x, 0 ≤ k x)
    (hu : Wide β k U) (hU : 0 < U) (hl : Gentle β k K) (hK : 0 ≤ K)
    {c : ℕ → Points β (l*n) → ℤ} (ht : Tiles (β^l) (unitX β (l*n)) c)
    (ha : a ≤ l) {δ F r : ℝ} (hd : ∀ n : ℕ, log (mass β k n) ≤ (γ+δ)*n+D)
    (hf : excess γ F β k) (hr : r ≤ (γ+δ)*a) :
    (sample h0 k (l*n)).E (fun x => exp (∑ j ∈ range n, r *
      flag ((sample h0 k (l*n)).aim (β^l) (β^a) (unitX β (l*n)) c j x))) ≤
        exp ((Law.Z K U D + δ*l)*n + (log 63 + K*3 + F)) := by
  let P := sample h0 k (l*n)
  let Y := unitX β (l*n)
  let t := fun j x => r * flag (P.aim (β^l) (β^a) Y c j x)
  have hp : P.Full := sample_full _ _ _
  have he (j : ℕ) : Reads (c (j+1)) (t j) := by
    intro x y e
    simp only [t,Law.aim,e,P.forecast_reads j x y (ht.nest j x y e)]
  have hi := P.process hp ht.nest he (P.aim_step hp hb hn hu hU hl hK ht ha hd hr) n
  have h1 : P.E (fun x => exp (∑ j ∈ range n, t j x)) * mass β k (l*n) ≤
      7 * exp (K*3) * (exp ((Law.Z K U D + (γ+δ)*l)*n) * 9) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left (P.ticket_init hp ht (unitX_size h0 _) k)
        (exp_pos _).le)) (by positivity))
    rw [← P.mul',← P.mul]
    exact P.mono fun x => by
      rw [mul_left_comm (7 * exp (K*3))]
      exact mul_le_mul_of_nonneg_left (ticket_final h0 hl hK ht x) (exp_pos _).le
  apply le_of_mul_le_mul_right _ (mass_pos h0 k (l*n))
  apply h1.trans
  rw [← log_le_log_iff (by positivity) (mul_pos (exp_pos _) (mass_pos h0 k (l*n))),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (exp_pos _).ne' (mass_pos h0 k (l*n)).ne',
    log_exp,log_exp,log_exp,show (63:ℝ) = 7*9 by norm_num,log_mul (by norm_num) (by norm_num)]
  have hx := hf (l*n)
  push_cast at hx
  linarith only [hx]

end
end Astra.Square
