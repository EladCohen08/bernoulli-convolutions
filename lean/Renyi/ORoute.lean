import Renyi.OSeed

/-! # Estimating the contribution of one offset to the terminal affinity -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω ι S : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype S]
variable {P : Law Ω} (Q : Law S) {Z : Ω → ℤ} {R t θ r : ℝ} {o l k : ℕ}
    {c : ℕ → Ω → ℤ}

def chosen (Z : Ω → ℤ) (P : Law Ω) (R t θ : ℝ) (c : ℕ → Ω → ℤ) (l k o : ℕ)
    (w : S × (ι → Ω)) :=
  flag (θ*k ≤ raised P R t (normalized R (l*(k+1)) Z) c l k o w.2)

def gauge (t r θ : ℝ) (k : ℕ) := (2+2*t) * exp (-(r*θ*k)/2)

lemma gauge_pos (ht : 0 < t) (r θ : ℝ) (k : ℕ) : 0 < gauge t r θ k := by
  unfold gauge; positivity

lemma gauge_sq (t r θ : ℝ) (k : ℕ) :
    (gauge t r θ k)^2 = (2+2*t)^2 * exp (-(r*θ*k)) := by
  rw [gauge,mul_pow,sq (exp _),← exp_add,add_halves]

theorem route (hp : P.Full) (hr : 1 < R) (ht : 2*R^l ≤ t) (hu : t ≤ 4*R^l)
    (hm : (Fintype.card ι:ℝ) = t^2) (hc : Tiles R (normalized R (l*(k+1)) Z) c)
    (ho : o ≤ l) (I : S → ℤ) (hd : 0 ≤ r) (θ : ℝ) :
    ∃ W, Flow (R^l) r W ∧ ∀ v,
      batch (Q.prod (P.iid ι)) (travel Z I) (chosen Z P R t θ c l k o) v ≤
      (gauge t r θ k)^2 * W k (project (R^(l-o)) v) := by
  have h0 : 0 < R := by linarith
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 1/4 ≤ R^l/t := (le_div_iff₀ ht').mpr (by linarith)
  have h2 : R^l/t ≤ 1/2 := (div_le_iff₀ ht').mpr (by linarith)
  let M := l*(k+1)
  let Y := normalized R M Z
  let X := stretch R Y (o+l)
  let d := stride c (o+l) l
  let z := fun i => centering R M (o+l) (I i)
  let H := fun i => beam P ι (R^l) t (z i) (R^l/t) r X d
  have hH (i) : Flow (R^l) r (H i) :=
    beam_flow P hp (one_le_pow₀ hr.le) ht hm (stride_tiles hc (o+l) l) h1 h2 hd _
  refine ⟨_,Flow.average Q hH,fun v => ?_⟩
  rw [batch,Law.prod_E,← Q.mul]
  apply Q.mono
  intro i
  dsimp only [H,beam]
  rw [← Law.mul]
  apply Law.mono
  intro x
  let a := raised P R t Y c l k o x
  let D := lens P (R^l) t (z i) (R^l/t) X d k (project (R^(l-o)) v) x
  change flag (θ*k ≤ a) * flag (shifted Z (I i) x = v) ≤ gauge t r θ k ^ 2 * (exp (r*a)*D)
  have hn : 0 ≤ D := (pot_pos one_pos _).le
  by_cases hx : θ*k ≤ a ∧ shifted Z (I i) x = v
  · rw [flag_true hx.1,flag_true hx.2,one_mul,gauge_sq,show (2+2*t)^2 * exp (-(r*θ*k)) * (exp (r*a)*D) =
      exp (-(r*θ*k)) * exp (r*a) * ((2+2*t)^2*D) by ring,← exp_add]
    have he : 1 ≤ exp (-(r*θ*k)+r*a) :=
      one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hx.1 hd])
    have hh : 1 ≤ (2+2*t)^2 * D := by
      dsimp only [D]
      rw [← hx.2]
      exact aligned_lens P hp h0 hm ht' h2 hc ho _ _
    linarith only [one_le_mul_of_one_le_of_one_le he hh]
  rw [← flag_and,flag_false hx]
  positivity

end
end Astra.Orders
