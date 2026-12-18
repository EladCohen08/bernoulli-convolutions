import Astra.Placement

/-! # Disjoint groups at one prescribed scale

Leave the last ⌈√n⌉ letters unused. Place successive blocks farther
to the left, growing their available space by a fixed integer factor B.
The width and probability loss do not enter the group count.
-/
open Filter Real
namespace Astra.Information
noncomputable section

def groupCount (B n : ℕ) := ⌊(1 / (4 * log B)) * log n⌋₊
def radius (B n k : ℕ) := B^k * ⌈√(n:ℝ)⌉₊

theorem radius_succ (B n k : ℕ) : radius B n (k+1) = B * radius B n k := by
  unfold radius
  rw [pow_succ', mul_assoc]

theorem radius_mono {B : ℕ} (hB : 1 < B) (n : ℕ) : Monotone (radius B n) :=
  monotone_nat_of_le_succ fun k => by rw [radius_succ]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem fits {B n : ℕ} (hB : 1 < B) (hn : 4 ≤ √(n:ℝ)) :
    radius B n (groupCount B n) ≤ n := by
  have hb : (1:ℝ) < B := by exact_mod_cast hB
  have hlog := log_pos hb
  have hns := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hn1 : (1:ℝ) < n := by nlinarith
  have hcnt : (groupCount B n : ℝ) * (4 * log B) ≤ log n := by
    apply (le_div_iff₀ (by positivity)).mp
    rw [div_eq_inv_mul]
    unfold groupCount
    rw [one_div]
    exact Nat.floor_le (mul_nonneg (by positivity) (log_pos hn1).le)
  have hx : ((B:ℝ) ^ groupCount B n)^2 ≤ √(n:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by linarith), log_pow, log_pow,
      log_sqrt (Nat.cast_nonneg _)]
    push_cast
    linarith
  have hmul : (B:ℝ) ^ groupCount B n * 2 ≤ √(n:ℝ) := by
    nlinarith [sq_nonneg ((B:ℝ) ^ groupCount B n - 2)]
  have hceil : (⌈√(n:ℝ)⌉₊ : ℝ) ≤ 2 * √(n:ℝ) := by
    linarith [Nat.ceil_lt_add_one (sqrt_nonneg (n:ℝ))]
  have he := mul_le_mul_of_nonneg_left hceil
    (show (0:ℝ) ≤ (B:ℝ) ^ groupCount B n by positivity)
  have hf := mul_le_mul_of_nonneg_right hmul (sqrt_nonneg (n:ℝ))
  unfold radius
  exact_mod_cast (show (B:ℝ) ^ groupCount B n * ⌈√(n:ℝ)⌉₊ ≤ n by linarith only [he,hf,hns])

theorem required_offset {lam b s : ℝ} (hl : 0 < lam) (hb : 0 < b) (hb' : b ≤ 1)
    {n : ℕ} (hs : s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n))
    (hn : -log b ≤ √(n:ℝ)) {r : ℕ} (hr : √(n:ℝ) ≤ r) :
    n * log lam - log (b*s) ∈ Set.Icc (0:ℝ) (2*r) := by
  have h1 := log_le_log (by positivity) hs.1
  have h2 := log_le_log (lt_of_lt_of_le (by positivity) hs.1) hs.2
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp] at h1
  rw [log_pow] at h2
  rw [log_mul hb.ne' (lt_of_lt_of_le (by positivity) hs.1).ne']
  constructor <;> linarith [log_nonpos hb.le hb']

def Packed (lam p : ℝ) (hp : 0 < p) (hp' : p < 1) (n k : ℕ) (a b s ε : ℝ) : Prop :=
  ∃ j l : Fin k → ℕ, (∀ i, 0 < l i ∧ j i + l i ≤ n) ∧
    (∀ i i', i < i' → j i' + l i' ≤ j i) ∧
    ∀ i, Placed lam p hp hp' (l i) (j i) a b s ε

theorem pack_groups {lam p : ℝ} (hl : 0 < lam) (hl' : lam < 1)
    {hp : 0 < p} {hp' : p < 1} {γ D ε b s : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    {C B n m : ℕ} (hC : 0 < C) (hB : 1 < B)
    (hlo : -log lam + 2 ≤ (γ * log 2 - -log lam) * C)
    (hhi : D * log 2 * C ≤ -log lam * B)
    (hs : s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n))
    (hn : 4 ≤ √(n:ℝ)) (hn' : -log b ≤ √(n:ℝ))
    (h : ∀ l : ℕ, √(n:ℝ) ≤ l → BlockPair lam p hp hp' l m γ D ε) :
    Packed lam p hp hp' n (groupCount B n) (lam*b/2^m) b s ε := by
  let r := radius B n
  have hm : Monotone r := radius_mono hB _
  have hr (i) : √(n:ℝ) ≤ (r i : ℝ) := by
    have hi := hm (Nat.zero_le i)
    simp only [r,radius,pow_zero,one_mul] at hi
    exact (Nat.le_ceil _).trans (by exact_mod_cast hi)
  have hrpos (i) : 0 < r i := by exact_mod_cast (show (0:ℝ) < r i by linarith [hr i])
  have hpos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have hpair (i : Fin (groupCount B n)) :=
    place_group hl hl' hb hpos
      (show B * r i ≤ n by rw [← radius_succ]; exact (hm i.isLt).trans (fits hB hn))
      hlo hhi (required_offset hl hb hb' hs hn' (hr i))
      (h (C * r i) ((hr i).trans (by exact_mod_cast Nat.le_mul_of_pos_left _ hC)))
  choose j hj hj' hjp using hpair
  refine ⟨j,fun i => C * r i, fun i => ⟨Nat.mul_pos hC (hrpos i),
    (hj i).trans (Nat.sub_le _ _)⟩, ?_,hjp⟩
  intro i i' he
  apply (hj i').trans
  refine le_trans (Nat.sub_le_sub_left ?_ n) (hj' i)
  rw [← radius_succ]
  exact hm he

/-- A logarithmic number of disjoint blocks at every required scale.
    The count constant is fixed before the desired loss is specified. -/
theorem entropy_packing (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hdist : Density.ExpSeparated lam)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hsur : log (1 / lam) < binEntropy p) :
    ∃ c > (0:ℝ), ∀ b ∈ Set.Ioc (0:ℝ) 1, ∀ ε > (0:ℝ), ∃ a ∈ Set.Ioo (0:ℝ) b,
      ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (lam^n * exp (-√(n:ℝ))) (lam^n),
        Packed lam p hp hp' n ⌊c * log n⌋₊ a b s ε := by
  have hl : (0:ℝ) < lam := h0
  have hl' : lam < 1 := h1
  obtain ⟨γ,D,_,hγ,_,hpairs⟩ := entropy_pair lam h0 h1 hdist hp hp' hsur
  rw [one_div,log_inv] at hγ
  obtain ⟨C,B,hC,hB,hlo,hhi⟩ := group_constants (D := D) (neg_pos.mpr (log_neg hl hl')) hγ
  have hlog := log_pos (show (1:ℝ) < B by exact_mod_cast hB)
  refine ⟨1 / (4 * log B), by positivity, fun b hb ε hε => ?_⟩
  obtain ⟨m,hm⟩ := (hpairs ε hε).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  have hb0 := hb.1
  refine ⟨lam * b / 2^m, ⟨by positivity, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
      (by nlinarith)
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 4, ht.eventually_ge_atTop (-log b),
    ht.eventually_ge_atTop (N:ℝ)] with n hn hn' hn''
  intro s hs
  exact pack_groups hl hl' hb.1 hb.2 hC hB hlo hhi hs hn hn'
    (fun l h => hN l (by exact_mod_cast hn''.trans h))

end
end Astra.Information
#print axioms Astra.Information.entropy_packing
