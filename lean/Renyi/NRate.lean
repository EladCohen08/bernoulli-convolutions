import Renyi.NEntropy

/-! # Existence of entropy rates at orders greater than one -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Code
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {D K q : ℝ}

def SmallLoss (P : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
    log D < ε*m ∧ log K < ε*m ∧ C.Decoupled P m D ∧ C.Boundary m K

lemma R_bdd (P : Measure Ω) [IsProbabilityMeasure P] (h : 1 < q) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => C.R P q n / n) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => C.R P q n / n) := by
  refine ⟨isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
    div_nonneg (C.R_range P h n).1 (Nat.cast_nonneg n)),
    isBoundedUnder_of_eventually_le (a := C.size) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (C.R_range P h n).2

lemma lower (ht : Measurable T) (h : 1 < q) (hm : 0 < m)
    (hD : 0 < D) (hd : C.Decoupled P m D) (hK : 0 < K) (hk : C.Boundary m K) :
    C.R P q m - log K - q*log D/(q-1) ≤ m*C.hq P q := by
  let a := (C.R P q m - log K - q*log D/(q-1))/m
  have hh (n : ℕ) : a*n - |a| * m ≤ C.R P q n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < m
      · have h' : (n:ℝ) ≤ m := Nat.cast_le.mpr hn.le
        exact (sub_nonpos.mpr (mul_le_mul (le_abs_self _) h' (by positivity) (abs_nonneg _))).trans
          (C.R_range P h n).1
      have h1 := ih (n-m) (by omega)
      have h2 := C.R_bound ht h hD hd hK hk (n-m)
      rw [Nat.add_sub_of_le (le_of_not_gt hn)] at h2
      have h3 : a*m = C.R P q m - log K - q*log D/(q-1) :=
        div_mul_cancel₀ _ (by positivity)
      rw [Nat.cast_sub (by omega : m ≤ n)] at h1
      linarith
  rw [mul_comm (m:ℝ),← div_le_iff₀ (by positivity : (0:ℝ) < m)]
  have h' := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (|a| * m)).const_sub a
  rw [sub_zero] at h'
  change a ≤ liminf (fun n : ℕ => C.R P q n / n) atTop
  refine h'.liminf_eq.ge.trans (liminf_le_liminf ?_ ?_ (C.R_bdd P h).2.isCoboundedUnder_ge)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show a - |a| * m/n = (a*n - |a| * m)/n by rw [sub_div,mul_div_cancel_right₀ _ (by positivity)]]
    exact div_le_div_of_nonneg_right (hh n) (by positivity)
  exact isBoundedUnder_of_eventually_ge (h'.eventually (eventually_ge_nhds (sub_one_lt _)))

lemma R_limit (ht : Measurable T) (h : 1 < q) (hc : C.SmallLoss P) :
    Tendsto (fun n : ℕ => C.R P q n / n) atTop (𝓝 (C.hq P q)) := by
  refine tendsto_order.mpr ⟨fun a ha => eventually_lt_of_lt_liminf ha (C.R_bdd P h).1,?_⟩
  intro a ha
  let p := q/(q-1)
  have hp : 0 < p := div_pos (zero_lt_one.trans h) (sub_pos.mpr h)
  let ε := (a-C.hq P q)/(1+p)
  have he : 0 < ε := div_pos (sub_pos.mpr ha) (by positivity)
  have hv : (1+p)*ε = a-C.hq P q := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hc ε he,eventually_gt_atTop 0] with m hh hm
  obtain ⟨D,K,hD,hK,h1,h2,hd,hk⟩ := hh
  have hl := C.lower ht h hm hD hd hK hk
  rw [show q*log D/(q-1) = p*log D by unfold p; ring] at hl
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < m)]
  linarith [mul_lt_mul_of_pos_left h1 hp,congrArg (fun x => x*(m:ℝ)) hv]

end
end Astra.Stationary.Code
