import Renyi.OJoin

/-! # Supplying the block estimates from the two entropy gaps -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square Square.Delay
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α}
    {β q a δ g c : ℝ} {K n : ℕ} {J : Finset ℕ}

def discount (δ : ℝ) (n : ℕ) := exp (-(4*δ)*n)

def Early (A : Alphabet α) (β q δ g : ℝ) (K n : ℕ) :=
  261^(q-1) * ((discount δ n ^ K)⁻¹ ^ (q-1) * Renyi.Z A β⁻¹ q n) ≤
  coarse A β q n * exp (-(g*n*q))

lemma exact_upper (A : Alphabet α) (β : ℝ) (hq : 1 < q) (n : ℕ) :
    log (Renyi.Z A β⁻¹ q n) ≤ -((q-1)*Renyi.h A β⁻¹ q)*n := by
  have he := Renyi.rate_le_block A β⁻¹ hq n
  unfold Renyi.H at he
  linarith only [(le_div_iff₀ (sub_pos.mpr hq)).mp he]

lemma early_eventually (h : Slope A β q a) (hq : 1 < q)
    (hd : 4*δ*K*(q-1)+g*q < (q-1)*Renyi.h A β⁻¹ q - a) :
    ∀ᶠ n : ℕ in atTop, Early A β q δ g K n := by
  let u := ((q-1)*Renyi.h A β⁻¹ q - a - (4*δ*K*(q-1)+g*q))/2
  have hu : 0 < u := half_pos (sub_pos.mpr hd)
  filter_upwards [h.lower hu,eventually_slope hu ((q-1)*log 261)] with n hn he
  have hz := Renyi.z_pos A β⁻¹ q n
  have ht := coarse_pos A β q n
  unfold Early discount
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by norm_num),log_mul (by positivity) hz.ne',log_rpow (by positivity),
    log_inv,log_pow,log_exp,log_mul ht.ne' (exp_pos _).ne',log_exp]
  unfold u at hn he
  linarith only [hn,he,exact_upper A β hq n]

lemma atom_discount (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    259 * discount δ n ≤ exp (-δ*n) * exp (-(δ*n)) := by
  filter_upwards [eventually_slope hδ (log 259)] with n hn
  rw [discount,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (exp_pos _).ne',log_mul (exp_pos _).ne' (exp_pos _).ne',
    log_exp,log_exp,log_exp]
  linarith [mul_nonneg hδ.le (Nat.cast_nonneg n)]

theorem make_offer (hb : 1 < β) (hq : 1 < q) (hδ : 0 < δ) (hg : 0 < g)
    (hc : g*q ≤ c) (hd : g ≤ δ) (hn : 0 < n) (hB : 64 ≤ β^n)
    (hJ : Delays (β^n) (block A β n) J) (hk : J.card ≤ K)
    (he : Early A β q δ g K n)
    (ha : 259*discount δ n ≤ exp (-δ*n) * exp (-(δ*n))) (hy : Young A β q δ c n) :
    Offer (wordLaw A n) q (β^n) (block A β n) J
      (marked (wordLaw A n) (β^n) (block A β n) J (discount δ n) K)
      (g*n) (toll q (coarse A β q n)) := by
  let P := wordLaw A n
  let X := block A β n
  let B := β^n
  let r := discount δ n
  let T := marked P B X J r K
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (Nat.cast_nonneg _))
  have hp : P.Full := fun x => Many.positive A n x
  have hx := block_bound A hb n
  have h1 : 1 < B := by unfold B; linarith
  have ht := coverage hp hJ h1 hx hr hr' hk
  refine offer_of_grid hq hB hx hp hJ ht (mul_pos hg (by positivity)) ?_ ?_
  · apply (now_bound P X J (B := B) hr hq K).weaken
    unfold P X
    rw [block_energy A hb hq]
    exact he
  intro d hpos x
  let Q := P.given (seen B X J d) x
  let F := fun y => flag (T d y)
  have hw (y) (hy : 0 < Q.w y * F y) : |(shiftOld B X d x y:ℝ)| ≤ β^n/2 := by
    have hh := old_width hp hJ hB hx d x y (pos_of_mul_pos_left hy (flag_nonneg _))
    have hu := abs_le.mp (round_err (moveOld B X d x y))
    unfold shiftOld
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,show 64 ≤ B from hB]
  have hv (v) : batch Q (shiftOld B X d x) F v ≤ exp (-δ*n) * exp (-(δ*n)) :=
    (old_mass hp h1 hr hpos x K v).trans ha
  exact subprob hy hq (fun _ => flag_nonneg _) (Q.le fun _ => flag_one _) hw hv
    (by linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)])
    (by linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg (zero_lt_one.trans hq).le (Nat.cast_nonneg n))])

end
end Astra.Orders
