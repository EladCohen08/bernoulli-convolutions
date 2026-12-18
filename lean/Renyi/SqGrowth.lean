import Renyi.SqShell
import Mathlib.Analysis.Subadditive

/-! # Exponential growth rate of the sampled weights -/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Square
noncomputable section

def Wide (β : ℝ) (k : ℝ → ℝ) (U : ℝ) :=
  ∀ (n : ℕ) (z : ℝ) (s : Finset ℤ), (∀ j ∈ s, |(j:ℝ)-z| ≤ 12*β^n) →
    ∑ j ∈ s, score β k n j ≤ U * mass β k n

variable {β U L γ : ℝ} {k : ℝ → ℝ}

lemma Wide.local_sum (hb : 0 < β) (hu : Wide β k U) : Local β k U :=
  fun n z s h => hu n z s fun i hi => (h i hi).trans (by linarith [pow_pos hb n])

lemma mass_submult (hb : 1 < β) (hu : Wide β k U) (hl : Gentle β k L) (hL : 0 ≤ L)
    (hU : 0 < U) (m n : ℕ) : mass β k (m+n) ≤
    exp L * U^2 * (mass β k m * mass β k n) := by
  have h0 : 0 < β := by linarith
  let s := frame (β^(m+n))
  let c := fun i : ℤ => ⌊β⁻¹^m * i⌋
  have hh (i : ℤ) : |β⁻¹^m * (i:ℝ) - c i| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  have hc (j : ℤ) (hj : j ∈ s.image c) : |(j:ℝ)-0| ≤ 12 * β^n := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have he : |β⁻¹^m * (i:ℝ)| ≤ β^n := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < β⁻¹^m),inv_pow,inv_mul_le_iff₀ (by positivity),
        ← pow_add]
      exact frame_mem.mp hi
    rw [sub_zero]
    linarith [abs_sub_abs_le_abs_sub (c i:ℝ) (β⁻¹^m * (i:ℝ)),abs_sub_comm (c i:ℝ)
      (β⁻¹^m * (i:ℝ)),hh i,one_le_pow₀ hb.le (n := n)]
  have hm := mass_pos h0 k m
  calc
    mass β k (m+n) =
        ∑ j ∈ s.image c, ∑ i ∈ s.filter (fun i => c i = j), score β k (m+n) i :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem c hi) _).symm
    _ ≤ ∑ j ∈ s.image c, (U*mass β k m) * (exp L * score β k n j) := by
      refine sum_le_sum fun j _ => ?_
      have hi := hu m (β^m*j) (s.filter (fun i => c i = j)) (by
        intro i hi
        rw [← (mem_filter.mp hi).2]
        have e := hh i
        rw [inv_pow,inv_mul_eq_div,div_sub' (by positivity),abs_div,
          abs_of_pos (by positivity : 0 < β^m),div_le_iff₀ (by positivity),one_mul] at e
        exact e.trans (show β^m ≤ 12*β^m by linarith [pow_pos h0 m]))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (mul_pos (exp_pos _) (score_pos ..)).le)
      rw [sum_mul]
      refine sum_le_sum fun i hx => ?_
      rw [score_split,← (mem_filter.mp hx).2]
      exact mul_le_mul_of_nonneg_left (by simpa using score_compare hl n hL (hh i))
        (score_pos ..).le
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (hu n 0 _ hc)
        (by positivity : 0 ≤ U*mass β k m*exp L)]

def Growth (β : ℝ) (k : ℝ → ℝ) (γ : ℝ) :=
  (∃ C : ℝ, ∀ n : ℕ, γ*n ≤ log (mass β k n) + C) ∧
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ, log (mass β k n) ≤ (γ+δ)*n + C

lemma finite_overhead (f : ℕ → ℝ) (a : ℝ) (h : ∀ᶠ n : ℕ in atTop, f n ≤ a*n) :
    ∃ C : ℝ, ∀ n : ℕ, f n ≤ a*n+C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨∑ j ∈ range N, |f j-a*j|,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · have he := single_le_sum (f := fun j : ℕ => |f j-a*j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
    linarith [le_abs_self (f n - a*n)]
  exact (hN n hn).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))

lemma positive_growth (hb : 1 < β) (hu : Wide β k U) (hl : Gentle β k L) (hL : 0 ≤ L)
    (hU : 1 ≤ U) (hz : k 0 = 0) (h : ¬ Subexp β k) :
    ∃ γ : ℝ, 0 < γ ∧ Growth β k γ := by
  have h0 : 0 < β := by linarith
  have hU' : 0 < U := by linarith
  let C := exp L * U^2
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_exp hL) (one_le_pow₀ hU)
  have hp : 0 < C := by linarith
  let f := fun n => log (mass β k n) + log C
  have hn (n : ℕ) : 0 ≤ f n := add_nonneg (log_nonneg (mass_one h0 hz n)) (log_nonneg hC)
  have hs : Subadditive f := by
    intro m n
    have hh := log_le_log (mass_pos h0 k (m+n)) (mass_submult hb hu hl hL hU' m n)
    change _ ≤ log (C * _) at hh
    rw [log_mul hp.ne' (mul_pos (mass_pos h0 k m) (mass_pos h0 k n)).ne',
      log_mul (mass_pos h0 k m).ne' (mass_pos h0 k n).ne'] at hh
    unfold f
    linarith
  have hd : BddBelow (Set.range fun n : ℕ => f n / n) :=
    ⟨0,by rintro _ ⟨n,rfl⟩; exact div_nonneg (hn n) (by positivity)⟩
  have hh : Growth β k hs.lim := by
    constructor
    · refine ⟨log C,fun n => ?_⟩
      cases n with
      | zero => simpa using hn 0
      | succ n =>
        rw [Subadditive.lim,← le_div_iff₀ (by positivity)]
        exact csInf_le (hd.mono (Set.image_subset_range _ (Set.Ici 1))) ⟨n+1,by simp,rfl⟩
    intro δ hδ
    apply finite_overhead
    filter_upwards [(hs.tendsto_lim hd).eventually
      (gt_mem_nhds (show hs.lim < hs.lim + δ by linarith)),eventually_gt_atTop 0] with n he hn'
    have ht := (div_lt_iff₀ (show (0:ℝ) < n by positivity)).mp he
    unfold f at ht
    linarith [log_nonneg hC]
  refine ⟨hs.lim,?_,hh⟩
  by_contra! hf
  exact h fun η hη => by
    obtain ⟨D,hD⟩ := hh.2 η hη
    exact ⟨D,fun n => (hD n).trans (by gcongr; linarith)⟩

end
end Astra.Square
