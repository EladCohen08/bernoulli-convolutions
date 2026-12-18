import Renyi.SqShell

/-!
# From an entropy barrier to summability on geometric shells
The weights are finite products. No convergence of a logarithmic
derivative or passage to a limiting product is needed here.
-/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β M U A : ℝ} {k : ℝ → ℝ} {n r : ℕ}

def record (β : ℝ) (k : ℝ → ℝ) (n : ℕ) :=
  (range (n+1)).sup' nonempty_range_add_one (mass β k)
lemma record_le {y : ℝ} (he : ∀ r ≤ n, mass β k r ≤ y) :
    record β k n ≤ y :=
  sup'_le _ _ (fun r hr => he r (Nat.le_of_lt_succ (mem_range.mp hr)))
lemma le_record (β : ℝ) (k : ℝ → ℝ) (hr : r ≤ n) :
    mass β k r ≤ record β k n :=
  le_sup' (mass β k) (mem_range.mpr (Nat.lt_succ_of_le hr))
lemma record_pos (β : ℝ) (k : ℝ → ℝ) (n : ℕ) : 0 < record β k n := by
  have h := le_record β k (Nat.zero_le n)
  rw [mass_zero] at h
  linarith
lemma record_mono (β : ℝ) (k : ℝ → ℝ) : Monotone (record β k) :=
  fun _ _ h => record_le (fun _ e => le_record β k (e.trans h))

lemma mass_step (hb : 1 < β) (hn : ∀ x, 0 ≤ k x) (n : ℕ) :
    mass β k (n+1) ≤ mass β k n + energy β k (n+1) := by
  let s := frame (β^(n+1))
  let p := fun i : ℤ => β^(n+1) < β*|(i:ℝ)|
  have hβ : 0 < β := by linarith
  have H : s.filter (fun i => ¬p i) ⊆ frame (β^n) := by
    intro i hi
    have hh := le_of_not_gt (mem_filter.mp hi).2
    rw [pow_succ'] at hh
    exact frame_mem.mpr (le_of_mul_le_mul_left hh hβ)
  rw [mass,← sum_filter_add_sum_filter_not _ p,add_comm]
  refine add_le_add ?_ le_rfl
  exact (sum_le_sum (s := s.filter fun i => ¬p i) fun i _ => score_anti hn β i (Nat.le_succ n)).trans
    (sum_le_sum_of_subset_of_nonneg H (fun i _ _ => (score_pos ..).le))

lemma record_step (hb : 1 < β) (hn : ∀ x, 0 ≤ k x) (n : ℕ) :
    record β k (n+1) ≤ record β k n + energy β k (n+1) := by
  apply record_le
  intro i hi
  rcases eq_or_lt_of_le hi with rfl|he
  · exact (mass_step hb hn _).trans (add_le_add (le_record _ _ le_rfl) le_rfl)
  exact le_add_of_le_of_nonneg (le_record _ _ (Nat.le_of_lt_succ he))
    (sum_nonneg fun _ _ => (score_pos ..).le)

lemma energy_small (hb : 1 < β) (ht : Tidy β k A) (hl : Local β k U) (hU : 0 < U)
    (hk : Function.Even k) (hd : Barrier β k) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, energy β k n ≤ record β k n / (n:ℝ)^b := by
  have hh := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (A + log U))
  filter_upwards [eventually_gt_atTop 0,hh,hd ((b:ℝ)+1) (by positivity)] with n hn hn' h
  by_contra! hbad
  have hR := record_pos β k n
  have he := (div_pos hR (by positivity : 0 < (n:ℝ)^b)).trans hbad
  apply h _ (grid_full _ _) _ (shell_sym hk he) (fun i => (start_size hb n i).1)
    (fun i => (start_size hb n i).2)
  intro r hr
  apply (shell_lower hb ht hl hU he hr (le_record β k (Nat.sub_le n r))).trans
  apply add_le_add le_rfl
  have hh := log_lt_log (by positivity) hbad
  rw [log_div hR.ne' (by positivity),log_pow] at hh
  rw [log_mul hU.ne' hR.ne']
  change A + log U ≤ log n at hn'
  linarith only [hh,hn']

private lemma ratio_step {u v C t : ℝ} (ht : 1 ≤ t) (hu : u ≤ C*t/(t+1))
    (hv : v ≤ u + v/(t+1)^2) : v ≤ C*(t+1)/(t+1+1) := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < 1 - 1/(t+1)^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith
  apply le_of_mul_le_mul_left _ h1
  have h2 : (1 - 1/(t+1)^2) * (C*(t+1)/(t+1+1)) = C*t/(t+1) := by
    field_simp
    ring
  rw [h2]
  apply le_trans _ hu
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith

lemma bounded_record (hb : 1 < β) (ht : Tidy β k A) (hl : Local β k U) (hU : 0 < U)
    (hk : Function.Even k) (hd : Barrier β k) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, record β k n ≤ K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((energy_small hb ht hl hU hk hd 2).and
    (eventually_ge_atTop 1))
  have hn := (hN N le_rfl).2
  let K := 2 * record β k N
  have hK : 0 < K := mul_pos (by norm_num) (record_pos _ _ _)
  refine ⟨K,hK,fun n => ?_⟩
  by_cases hn' : n < N
  · exact (record_mono β k hn'.le).trans (by unfold K; linarith [record_pos β k N])
  have hh : ∀ j : ℕ, N ≤ j → record β k j ≤ K*j/(j+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [le_div_iff₀ (by positivity)]
      unfold K
      nlinarith only [mul_le_mul_of_nonneg_left
        (show (1:ℝ) ≤ N by exact_mod_cast hn) (record_pos β k N).le]
    | succ j hj ih =>
      push_cast
      apply ratio_step (by exact_mod_cast hn.trans hj) ih
      have ht' := (hN (j+1) (by omega)).1
      push_cast at ht'
      exact (record_step hb ht.pos _).trans (add_le_add le_rfl ht')
  apply (hh n (le_of_not_gt hn')).trans
  rw [div_le_iff₀ (by positivity)]
  nlinarith

def SummableShells (β : ℝ) (k : ℝ → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ (∀ n, mass β k n ≤ K) ∧
    ∀ b : ℕ, ∀ᶠ n : ℕ in atTop, energy β k n ≤ K / (n:ℝ)^b

theorem summable_shells (hb : 1 < β) (ht : Tidy β k A) (hl : Local β k U) (hU : 0 < U)
    (hk : Function.Even k) (hd : Barrier β k) : SummableShells β k := by
  obtain ⟨K,hK,h⟩ := bounded_record hb ht hl hU hk hd
  refine ⟨K,hK,fun n => (le_record β k le_rfl).trans (h n),fun b => ?_⟩
  filter_upwards [energy_small hb ht hl hU hk hd b] with n he
  exact he.trans (div_le_div_of_nonneg_right (h n) (by positivity))

end
end Astra.Square
#print axioms Astra.Square.summable_shells
