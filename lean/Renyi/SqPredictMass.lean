import Renyi.SqCoupon

/-! # Exponential moments for a predictable compression of frequency codes -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β U K r γ D : ℝ} {l a : ℕ} {k : ℝ → ℝ}
variable {Ω : Type} [Fintype Ω] {Y : Ω → ℝ} {c : ℕ → Ω → ℤ}

namespace Law
variable (P : Law Ω)

def Z (K U D : ℝ) := 6*K+log U+log 2+D

lemma aim_step (hp : P.Full) (hb : 1 < β) (hn : ∀ x, 0 ≤ k x)
    (hu : Wide β k U) (hU : 0 < U) (hl : Gentle β k K) (hK : 0 ≤ K)
    (ht : Tiles (β^l) Y c) (ha : a ≤ l)
    (hd : ∀ n : ℕ, log (mass β k n) ≤ γ*n+D) (hr : r ≤ γ*a)
    (j : ℕ) (x : Ω) :
    (P.given (c j) x).E (fun y => exp (r * flag (P.aim (β^l) (β^a) Y c j y)) *
      P.ticket β k l c (j+1) y) ≤
      exp (Z K U D + γ*l) * P.ticket β k l c j x := by
  have h0 : 0 < β := by linarith
  let t := P.ticket β k l c j x
  have ht0 : 0 < t := div_pos (score_pos ..) (P.cell_pos hp _ _)
  let z := P.forecast (β^l) Y c j x
  let f := fun i : ℤ => exp (r * flag (hit (β^l) (β^a) z i)) * score β k l i
  calc
    _ ≤ (P.given (c j) x).E (fun y => exp (6*K) * t *
          (f (c (j+1) y) / P.chance (c j) (c (j+1)) y)) := by
      apply P.given_mono hp
      intro y hy
      unfold aim
      rw [P.forecast_reads j y x hy]
      refine (mul_le_mul_of_nonneg_left (P.ticket_step hp hb ht hl hK j hy)
        (exp_pos _).le).trans_eq ?_
      unfold f z t
      ring
    _ = exp (6*K)*t * (∑ i ∈ branch (c j) (c (j+1)) x, f i) := by
      rw [mul,P.fibre_test hp (ht.nest j)]
    _ ≤ exp (6*K)*t * (U * (mass β k l + exp r * mass β k (l-a))) :=
      mul_le_mul_of_nonneg_left (interval_cost hb hn hu ha r z _
        (P.branch_range hp ht (one_le_pow₀ hb.le) j x)) (by positivity)
    _ ≤ exp (6*K)*t * (U * (2 * exp (γ*l+D))) := by
      have h1 := (log_le_iff_le_exp (mass_pos h0 k l)).mp (hd l)
      have h2 : exp r * mass β k (l-a) ≤ exp (γ*l+D) := by
        rw [← log_le_iff_le_exp (mul_pos (exp_pos _) (mass_pos h0 k (l-a))),
          log_mul (exp_pos _).ne' (mass_pos h0 k _).ne',log_exp]
        have e := hd (l-a)
        rw [Nat.cast_sub ha] at e
        linarith
      gcongr
      linarith
    _ = _ := by
      unfold Z
      rw [show 6*K+log U+log 2+D+γ*l = 6*K+log U+log 2+(γ*l+D) by ring,
        exp_add _ (γ*l+D),exp_add _ (log 2),exp_add _ (log U),exp_log hU,exp_log (by norm_num : (0:ℝ)<2)]
      unfold t
      ring

lemma ticket_init (hp : P.Full) (ht : Tiles (β^l) Y c) (hy : ∀ x, |Y x| ≤ 1)
    (k : ℝ → ℝ) : P.E (P.ticket β k l c 0) ≤ 9 := by
  let d := c 0
  have he (x : Ω) : P.ticket β k l c 0 x = 1 / P.cell d x := by
    simp [ticket,d,score,charge]
  rw [funext he]
  have ha : ∀ i ∈ univ.image d, i ∈ Icc (-4 : ℤ) 4 := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    have h := ht.close 0 x
    simp only [pow_zero,one_mul] at h
    have hh : |(d x:ℝ)| ≤ 4 := by
      unfold d
      linarith [abs_sub_abs_le_abs_sub (c 0 x:ℝ) (Y x),abs_sub_comm (c 0 x:ℝ) (Y x),hy x]
    rw [mem_Icc,← abs_le]
    exact_mod_cast hh
  have hs := P.fibre_test hp (c := fun _ => ()) (d := d) (fun _ _ _ => rfl)
  have hx : Nonempty Ω := by
    by_contra! h
    have he := P.total
    simp at he
  obtain ⟨x⟩ := hx
  have h1 (y : Ω) : P.cell (fun _ => ()) y = 1 := by simp [cell_eq,pr]
  have h2 (f : Ω → ℝ) : (P.given (fun _ => ()) x).E f = P.E f := by
    simp [E,P.given_w hp,h1]
  have h3 := hs x (fun _ => 1)
  simp [chance,h1,h2,branch] at h3
  simp only [one_div]
  refine h3.le.trans ?_
  norm_cast
  refine (card_le_card (t := Icc (-4:ℤ) 4) ?_).trans (by decide)
  intro i hi
  exact ha i (by simpa only [mem_image] using hi)

end Law
end
end Astra.Square
