import Renyi.RCutoff

/-! # Two low-cost trajectories in one interval must start close together -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open Filter
variable {β A D : ℝ} {k : ℝ → ℝ}

def orbit (β : ℝ) (k : ℝ → ℝ) (n : ℕ) (x : ℝ) := ∑ i ∈ range (n+1), k (β^i*x)

lemma orbit_step (h : Tidy β k A) (n : ℕ) (x : ℝ) :
    orbit β k n x ≤ A + orbit β k n (β*x) := by
  have ht : orbit β k n x ≤ orbit β k (n+1) x :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => h.pos _)
  refine ht.trans ?_
  rw [orbit,sum_range_succ',pow_zero,one_mul,add_comm]
  exact add_le_add (h.cap x) (le_of_eq (sum_congr rfl fun i _ => by rw [pow_succ,mul_assoc]))

lemma range_expand (hb : 1 < β) (hb' : 2 ≤ β^2) (h : Tidy β k A)
    {n : ℕ} {v : ℝ} (hu : ∀ x : ℝ, 1 ≤ β*|x| → |x| ≤ 1 → v ≤ orbit β k n x)
    (x : ℝ) (hx : 1 ≤ β*|x|) (hx' : |x| ≤ 2) :
    v ≤ 2*A + orbit β k n x := by
  have hp : 0 < β := by linarith
  have hA := h.apos
  have step (z : ℝ) : orbit β k n (z/β) ≤ A + orbit β k n z := by
    simpa only [mul_div_cancel₀ _ hp.ne'] using orbit_step h n (z/β)
  have h1 (z : ℝ) : β*|z/β| = |z| := by rw [abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  rcases le_total |x| 1 with h0|h0
  · linarith [hu _ hx h0]
  rcases le_total |x/β| 1 with h2|h2
  · linarith [step x,hu (x/β) (by rwa [h1]) h2]
  have h3 : |x/β/β| ≤ 1 := by
    rw [div_div,abs_div,abs_of_pos (by positivity : 0 < β*β),div_le_one (by positivity)]
    nlinarith
  linarith only [step x,step (x/β),hu (x/β/β) (by rwa [h1]) h3]

lemma orbit_sub (h : Tidy β k A) (hd : 0 < D) (hk : AddCost k D) (n : ℕ) (x y : ℝ) :
    orbit β k n (x-y) ≤ 2*(1+D*A)*(orbit β k n x + orbit β k n y) := by
  have he (u v : ℝ) : k (u-v) ≤ 2*(1+D*A)*(k u + k v) := by
    have h0 := h.apos
    linarith only [hk u v,h.pos (u+v),mul_le_mul_of_nonneg_left (h.cap v)
      (mul_nonneg hd.le (h.pos u)),mul_nonneg (mul_nonneg hd.le (show 0 ≤ A by linarith)) (h.pos v)]
  rw [orbit,orbit,orbit,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by rw [mul_sub]; exact he _ _

def Apart (β : ℝ) (k : ℝ → ℝ) :=
  ∀ U : ℝ, 0 < U → ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ,
    1 ≤ β*|x-y| → |x-y| ≤ 2 → orbit β k n y ≤ orbit β k n x →
    U*log n ≤ orbit β k n x

theorem separate (hb : 1 < β) (hb' : 2 ≤ β^2) (h : Tidy β k A)
    (hd : 0 < D) (hk : AddCost k D) (hf : Diverges β k) : Apart β k := by
  intro U hu
  have ha := zero_lt_one.trans_le h.apos
  let L := 1+D*A
  have hl : 0 < L := by unfold L; positivity
  have ht := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*A))
  filter_upwards [hf (4*L*U+1) (by positivity),ht] with n hn hn'
  intro x y hx hx' he
  have h1 := range_expand hb hb' h (n := n) (v := (4*L*U+1)*log n) hn (x-y) hx hx'
  have h2 := orbit_sub h hd hk n x y
  change 2*A ≤ log n at hn'
  change orbit β k n (x-y) ≤ 2*L*_ at h2
  apply (mul_le_mul_iff_right₀ hl).mp
  linarith only [h1,h2,hn',mul_le_mul_of_nonneg_left he hl.le]

end
end Astra.Translate
