import Renyi.OScatter

/-! # Turning the two errors into a uniform exponential saving -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α}
    {β t θ q a d δ g : ℝ} {L l : ℕ}

lemma small_error (hg : 0 < g) (hd : 64*g ≤ δ) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, √(t^2 * exp (-(δ/8)*n)) ≤ exp (-g*n)/2 := by
  filter_upwards [eventually_slope hg (log t + log 2)] with n hn
  rw [sqrt_mul (sq_nonneg _),sqrt_sq ht.le,sqrt_ex,
    ← log_le_log_iff (by positivity) (by positivity),log_mul ht.ne' (exp_pos _).ne',
    log_div (exp_pos _).ne' (by norm_num),log_exp,log_exp]
  linarith only [hn,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n),
    mul_nonneg hg.le (Nat.cast_nonneg n)]

lemma large_error (h : Slope A β q a) (hb : 1 < β) (hg : 0 < g)
    (hd : 16*g ≤ d*θ) (hL : 0 < L) (hl : 0 < l) (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, let n := L*(k+1)
      l*(gauge t (d*L) θ k * (3*β^L * (exp ((g-a/2)*L*k)*entry q))) ≤
        √(coarse A β q n) * (exp (-g*n)/2) := by
  have hn : Tendsto (fun k : ℕ => L*(k+1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hL)) tendsto_id
  let C := (l:ℝ)*(2+2*t)*(3*β^L)*entry q
  have hC : 0 < C := by have := entry_pos q; unfold C; positivity
  filter_upwards [hn.eventually (h.lower hg),eventually_slope
    (by positivity : 0 < g*L) (log C+log 2+(a/2+3*g/2)*L)]
    with k hn' hk
  intro n
  have hu : exp (-(a+g)*n) ≤ coarse A β q n :=
    (le_log_iff_exp_le (coarse_pos ..)).mp hn'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hu) (by positivity))
  rw [sqrt_ex,show (l:ℝ)*(gauge t (d*L) θ k * (3*β^L*(exp ((g-a/2)*L*k)*entry q))) =
      C*exp (-(d*L*θ*k)/2+(g-a/2)*L*k) by rw [exp_add]; unfold C gauge; ring,
    ← log_le_log_iff (by positivity) (by positivity),log_mul hC.ne' (exp_pos _).ne',
    log_mul (exp_pos _).ne' (by positivity),log_div (exp_pos _).ne' (by norm_num),
    log_exp,log_exp,log_exp]
  unfold n
  push_cast
  linarith only [hk,mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ (L:ℝ)*k),show 0 ≤ g*L*k from by positivity]

lemma saving (h : Slope A β q a) (hb : 1 < β) (hg : 0 < g)
    (hd : 16*g ≤ d*θ) (hδ : 64*g ≤ δ) (hL : 0 < L) (hl : 0 < l) (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, let n := L*(k+1)
      √(coarse A β q n) * √(t^2 * exp (-(δ/8)*n)) +
        l*(gauge t (d*L) θ k * (3*β^L * (exp ((g-a/2)*L*k)*entry q))) ≤
      √(coarse A β q n) * exp (-g*n) := by
  have hn : Tendsto (fun k : ℕ => L*(k+1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hL)) tendsto_id
  filter_upwards [hn.eventually (small_error hg hδ t ht),
    large_error h hb hg hd hL hl ht] with k ha he
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _)) he).trans_eq (by ring)

lemma dyadic (B : ℝ) (hb : 1 ≤ B) :
    ∃ r : ℕ, 2*B ≤ (2:ℝ)^r ∧ (2:ℝ)^r ≤ 4*B := by
  have hex : ∃ j : ℕ, 2*B ≤ (2:ℝ)^j :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (2*B))).exists
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  generalize he : Nat.find hex = n
  cases n with
  | zero => simp; linarith
  | succ k =>
    have hi := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [pow_succ]; linarith

end
end Astra.Orders
