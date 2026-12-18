import Astra.BinaryBlock

/-! # Uniform choice of scale parameters for a single block

The width m controls the unpaired mass independently of the block
length n. A depth rate γ in bits consumes γ log 2 nats per letter.
-/
open Finset Real Filter
open scoped Topology
namespace Astra.Information
noncomputable section

def blockLoss (c : ℝ) (m : ℕ) :=
  3 * exp (-(c * m)) + (2 * (2 + log 2)^2 + 64) / (c^2 * m)

theorem blockLoss_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (blockLoss c) atTop (𝓝 0) := by
  have ha := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul 3
  have hb := (tendsto_const_nhds (x := 2 * (2 + log 2)^2 + 64)).div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hc))
  have h := ha.add hb
  rw [mul_zero, zero_add] at h
  exact h

private theorem blockLoss_bound {c : ℝ} (hc : 0 < c) {n m N : ℕ} (hm : 0 < m)
    (hN : 0 < N) (hn : n ≤ m * N) :
    3 * exp (-(c * m)) + (2 * n * (2 + log 2)^2 + 64 * N) / ((c * m)^2 * N) ≤
      blockLoss c m := by
  unfold blockLoss
  refine add_le_add le_rfl ?_
  have hn' : (n:ℝ) ≤ m * (N:ℝ) := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : (c * m)^2 * N = (c^2 * m) * (m * (N:ℝ)) := by ring
  rw [he, ← div_div, div_le_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_right hn' (sq_nonneg (2 + log 2))
  have hb := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) N)
  field_simp
  linarith

private theorem blockSurplus {c γ H : ℝ} {m n N K D : ℕ} (hγ : 0 ≤ γ)
    (hc : 0 < c) (he : 6 * c * (D + 1) = H - γ * log 2)
    (hn : m * N ≤ (D + 1) * n)
    (hsize : 2 * (log 2 + log K) ≤ (H - γ * log 2) * n) :
    3 * (c * m) * N + ((⌈γ * n⌉₊ : ℝ) * log 2 + log K) ≤ n * H := by
  have h1 : (m:ℝ) * N ≤ (D + 1) * (n:ℝ) := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  have h3 := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (show 0 ≤ γ * n by positivity)).le (log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith only [h2,h3,hsize,congrArg (fun a : ℝ => a * n) he]

def BlockPair (lam p : ℝ) (hp : 0 < p) (hp' : p < 1) (n m : ℕ)
    (γ D ε : ℝ) : Prop :=
  ∃ v : ℕ, γ * n ≤ v ∧ (v:ℝ) ≤ D * n ∧ ∃ r : (Fin n → Bool) → ℝ,
    (∀ x, 0 ≤ r x ∧ r x ≤ (coin n p hp hp').wt x) ∧
    Paired (apart (value n lam) v (v+m)) ((coin n p hp hp').wt - r) ∧ ∑ x, r x ≤ ε

theorem fixed_width (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hdist : Density.ExpSeparated lam)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (γ : ℝ) (hγ : 0 ≤ γ)
    (hs : γ * log 2 < binEntropy p) :
    ∃ D > (0:ℝ), ∃ c > (0:ℝ), ∀ m : ℕ, 0 < m →
      ∀ᶠ n : ℕ in atTop, BlockPair lam p hp hp' n m γ D (blockLoss c m) := by
  obtain ⟨C,hC⟩ := hdist
  obtain ⟨d,hd'⟩ := exists_nat_gt (max 0 (C / log 2))
  have hd : 0 < d := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hd')
  have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
  have hCd := (div_lt_iff₀ hlog).mp (lt_of_le_of_lt (le_max_right _ _) hd')
  let c := (binEntropy p - γ * log 2) / (6 * (d + 1))
  have hc : 0 < c := div_pos (sub_pos.mpr hs) (by positivity)
  have he : 6 * c * (d + 1) = binEntropy p - γ * log 2 := by unfold c; field_simp
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / (1 - lam))
  refine ⟨γ + d + 1, by positivity, c,hc,fun m hm => ?_⟩
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hs)).eventually_ge_atTop
      (2 * (log 2 + log K))] with n hn hsize
  let N := d * n / m + 1
  let t := fun j => ⌈γ * n⌉₊ + m * j
  have ht : Monotone t := fun i j hij => Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _
  have hN : 0 < N := Nat.succ_pos _
  have hNd : d * n < m * N := Nat.lt_mul_div_succ _ hm
  have hNu : m * N ≤ (d + 1) * n := by
    unfold N
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hn
  have hsep : Function.Injective (realCell (digits n lam) (t N)) := by
    apply terminal_injective n lam C (hC n)
    have htn : (d:ℝ) * n ≤ (t N:ℝ) := by exact_mod_cast hNd.le.trans (Nat.le_add_left _ _)
    linarith only [mul_le_mul_of_nonneg_right hCd.le (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right htn hlog.le]
  have hsur := blockSurplus hγ hc he hNu hsize
  obtain ⟨j,hj,r,hr,hpair,hl⟩ := binary_block hp hp' n lam h0 h1 K hK t ht N hN
    hsep (c*m) (by positivity) (by simpa [t] using hsur)
  have hj' : m * j ≤ d * n := (Nat.mul_le_mul_left m (Nat.le_of_lt_succ hj)).trans
    (Nat.mul_div_le _ _)
  refine ⟨t j, ?_, ?_, r,hr,?_,hl.trans (blockLoss_bound hc hm hN
    ((Nat.le_mul_of_pos_left n hd).trans hNd.le))⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ (m*j))
  · have hnj : (m:ℝ) * j ≤ d * (n:ℝ) := by exact_mod_cast hj'
    have hnp : (1:ℝ) ≤ n := by exact_mod_cast hm.trans_le hn
    unfold t
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ γ * n by positivity)]
  · simpa only [t, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hpair

/-- One fair pair at a depth strictly beyond the natural contraction
    scale, with arbitrarily small loss and a uniform window width. -/
theorem entropy_pair (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hdist : Density.ExpSeparated lam)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : log (1 / lam) < binEntropy p) :
    ∃ γ D : ℝ, 0 < γ ∧ log (1 / lam) < γ * log 2 ∧ 0 < D ∧
      ∀ ε > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        BlockPair lam p hp hp' n m γ D ε := by
  have hlog := log_pos (show (1:ℝ) < 1 / (lam : ℝ) from
    (one_lt_div (h0)).mpr (h1))
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨a,ha,hb⟩ := exists_between hs
  have hγ := div_pos (hlog.trans ha) h2
  have he := div_mul_cancel₀ a h2.ne'
  obtain ⟨D,hD,c,hc,h⟩ := fixed_width lam h0 h1 hdist hp hp' _ hγ.le (he.trans_lt hb)
  refine ⟨_, D,hγ,ha.trans_eq he.symm,hD,fun ε hε => ?_⟩
  filter_upwards [eventually_gt_atTop 0, (blockLoss_limit hc).eventually_lt_const hε]
    with m hm hm'
  filter_upwards [h m hm] with n hn
  obtain ⟨v,hv,hv',r,hr,hpair,hl⟩ := hn
  exact ⟨v,hv,hv',r,hr,hpair,hl.trans hm'.le⟩

end
end Astra.Information
#print axioms Astra.Information.entropy_pair
