import Renyi.DSpread

/-! # Converting damping of weights to a Hellinger bound -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

open Filter
variable {a δ c q : ℝ} {m n : ℕ} {f : ℕ → ℤ → ℝ}

lemma hist_weight {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℤ)
    {g : ℤ → ℝ} (hg : ∀ i, 0 ≤ g i) (s : Finset ℤ) :
    ∑ i ∈ s, g i * hist P X i ≤ P.E (fun x => g (X x)) := by
  simp only [hist,Law.pr,← P.mul,← P.sumE]
  apply P.mono
  intro x
  by_cases e : X x ∈ s
  · rw [sum_eq_single_of_mem _ e,flag_true rfl,mul_one]
    intro j _ hj
    simp [Ne.symm hj]
  rw [sum_eq_zero]
  · exact hg _
  exact fun j hj => by rw [flag_false fun (h : X x = j) => e (h.symm ▸ hj),mul_zero]

def Distinctive (f : ℕ → ℤ → ℝ) (q δ g : ℝ) (m n : ℕ) :=
  ∀ {Ω S : Type} [Fintype Ω] [Fintype S] {P : Law Ω} {Z : Ω → ℤ},
  Noise P Z 2 δ n → ∀ (Q : Law S) (I : S → ℤ),
    affinity (bits n) (fun i => f n i ^ q) (hist (Q.prod (P.iid (Fin m))) (travel Z I)) ≤
      √(powerSum f q n) * exp (-g*n)

lemma Damped.affinity_bound (h : Damped f (a-2*c) δ m n)
    (hq : 1 < q) (hf : ∀ j i, 0 ≤ f j i) (hlarge : log 2 ≤ q*c/2)
    (hp : exp ((a-c/2)*q*n) ≤ powerSum f q n) (hn : log 2 < c/2*n) :
    Distinctive f q δ (c/4) m n := by
  intro Ω S _ _ P Z hz Q I
  let W := Q.prod (P.iid (Fin m))
  let Y : S × (Fin m → Ω) → ℤ := travel Z I
  have he : affinity (bits n) (fun i => f n i ^ q) (hist W Y) =
      affinity (bits n) (fun i => f n i^(q-1)) (fun i => f n i * hist W Y i) := by
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [power_step (hf n i) hq,sqrt_mul (hf n i),sqrt_mul (hf n i)]
    ring
  rw [he]
  refine (affinity_le (fun i => rpow_nonneg (hf n i) (q-1))
    (fun i => mul_nonneg (hf n i) (hist_nn W Y i)) (powerSum_one_less hq hf hlarge hp)
    ((hist_weight W Y (hf n) (bits n)).trans (h hz Q I))).trans ?_
  have hu := powerSum_nn hf q n
  rw [← sqrt_mul (by positivity),sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hu,mul_right_comm (2 * _),mul_comm (powerSum f q n)]
  apply mul_le_mul_of_nonneg_right _ hu
  rw [sq,← exp_add]
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp,log_exp]
  linarith

def slice (f : ℕ → ℤ → ℝ) (n : ℕ) (i : ℤ) := if i ∈ bits n then f n i else 0

lemma slice_nn (hf : ∀ j i, 0 ≤ f j i) (n : ℕ) (i : ℤ) : 0 ≤ slice f n i := by
  unfold slice
  split
  · exact hf ..
  exact le_rfl

lemma slice_budget (hf : ∀ j i, 0 ≤ f j i) (hq : 1 < q) (n : ℕ) :
    Budget q (slice f n) (powerSum f q n) := by
  intro s
  calc
    _ = ∑ i ∈ s ∩ bits n, (slice f n i)^q := by
      symm
      apply sum_subset inter_subset_left
      intro i hi he
      rw [slice,ite_eq_right (fun h => he (mem_inter.mpr ⟨hi,h⟩)),zero_rpow (by linarith : q ≠ 0)]
    _ = ∑ i ∈ s ∩ bits n, (f n i)^q := sum_congr rfl fun i hi => by
      rw [slice,ite_eq_left (mem_inter.mp hi).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun i _ _ => rpow_nonneg (hf n i) q)

def wave (f : ℕ → ℤ → ℝ) (q : ℝ) (n : ℕ) (i : ℤ) := √(slice f n i ^ q)
lemma wave_square (hf : ∀ j i, 0 ≤ f j i) {i : ℤ} (hi : i ∈ bits n) :
    wave f q n i ^ 2 = f n i ^ q := by
  rw [wave,slice,ite_eq_left hi,sq_sqrt (rpow_nonneg (hf ..) _)]

lemma wave_window (hf : ∀ j i, 0 ≤ f j i) (hq : 1 < q) (n : ℕ) :
    Window (wave f q n) (bits n) (powerSum f q n) := by
  refine ⟨fun i => sqrt_nonneg _,fun i hi => ?_,sum_congr rfl fun i hi => wave_square hf hi⟩
  rw [wave,slice,ite_eq_right hi,zero_rpow (by linarith : q ≠ 0),sqrt_zero]

end
end Astra.Dyad
