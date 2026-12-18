import Astra.ElimA

/-!
# Endpoints: resultant height bound (§4 (5)) and the common factor step (§5)

* `resultant_htLe`: for `P, Q ∈ K[X][Y]` with coefficients of height `≤ Λ` and `X`-degree `≤ n`
  and `Y`-degree `≤ t`, the resultant in `Y` has height `≤ elimC K t * (Λ + n + 1)` and
  `X`-degree `≤ 2 t n`.
* `dvd_of_common_zero`: if moreover `P` is irreducible of positive `Y`-degree, `P(x,y) = Q(x,y) = 0`
  and `h(x) > elimC' K t * (Λ + n + 1)`, then `P ∣ Q`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable (K : Type*) [Field K] [NumberField K]

/-- Constant of the resultant height bound (depends only on `[K:ℚ]` and `t`). -/
def elimC (t : ℕ) : ℝ := (2 * t).factorial * (2 * t + 1) * (Module.finrank ℚ K + 1)

/-- Constant of the height threshold in the common factor step. -/
def elimC' (t : ℕ) : ℝ := 2 * elimC K t + 2 * Module.finrank ℚ K * t

variable {K}

lemma elimC_nonneg (t : ℕ) : 0 ≤ elimC K t := by unfold elimC; positivity

lemma bound_le_elimC {Λ : ℝ} (hΛ : 0 ≤ Λ) {m k t n : ℕ} (hm : m ≤ t) (hk : k ≤ t) :
    ((m + k).factorial : ℝ) * (((m : ℝ) + k) * (Λ + Module.finrank ℚ K * log (n + 1)) +
      Module.finrank ℚ K * log 2) ≤ elimC K t * (Λ + n + 1) := by
  set r : ℝ := (Module.finrank ℚ K : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hl1 : log ((n : ℝ) + 1) ≤ n := by
    have := log_le_sub_one_of_pos (x := (n : ℝ) + 1) (by positivity); linarith
  have hl2 : log (2 : ℝ) ≤ 1 := by
    have := log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num); linarith
  have hl1' : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl2' : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hN : ((m : ℝ) + k) ≤ 2 * t := by exact_mod_cast (by omega : m + k ≤ 2 * t)
  have hN0 : (0 : ℝ) ≤ ((m : ℝ) + k) := by positivity
  have hF : ((m + k).factorial : ℝ) ≤ (2 * t).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hF0 : (0 : ℝ) ≤ (m + k).factorial := Nat.cast_nonneg _
  have hinner : ((m : ℝ) + k) * (Λ + r * log (n + 1)) + r * log 2 ≤
      (2 * t + 1) * (r + 1) * (Λ + n + 1) := by
    have a1 : r * log ((n : ℝ) + 1) ≤ r * n := mul_le_mul_of_nonneg_left hl1 hr
    have a2 : r * log (2 : ℝ) ≤ r := by
      have := mul_le_mul_of_nonneg_left hl2 hr; linarith
    have hS : 0 ≤ Λ + n := by positivity
    have a3 : Λ + r * log ((n : ℝ) + 1) ≤ (r + 1) * (Λ + n + 1) := by
      have : Λ + r * n ≤ (r + 1) * (Λ + n + 1) := by
        have e : (r + 1) * (Λ + n + 1) = Λ + r * n + (r * Λ + n + r + 1) := by ring
        rw [e]; have : 0 ≤ r * Λ := mul_nonneg hr hΛ; linarith
      linarith
    have a4 : 0 ≤ Λ + r * log ((n : ℝ) + 1) := by positivity
    have a5 : ((m : ℝ) + k) * (Λ + r * log (n + 1)) ≤ 2 * t * ((r + 1) * (Λ + n + 1)) :=
      mul_le_mul hN a3 a4 (by positivity)
    have a6 : r ≤ (r + 1) * (Λ + n + 1) := by
      have e : (r + 1) * (Λ + n + 1) = r + ((r + 1) * (Λ + n) + 1) := by ring
      rw [e]; have : 0 ≤ (r + 1) * (Λ + n) := by positivity
      linarith
    have e : (2 * (t : ℝ) + 1) * (r + 1) * (Λ + n + 1) =
        2 * t * ((r + 1) * (Λ + n + 1)) + (r + 1) * (Λ + n + 1) := by ring
    rw [e]; linarith
  have hinner0 : 0 ≤ ((m : ℝ) + k) * (Λ + r * log (n + 1)) + r * log 2 := by positivity
  unfold elimC
  calc ((m + k).factorial : ℝ) * (((m : ℝ) + k) * (Λ + r * log (n + 1)) + r * log 2)
      ≤ (2 * t).factorial * ((2 * t + 1) * (r + 1) * (Λ + n + 1)) :=
        mul_le_mul hF hinner hinner0 (Nat.cast_nonneg _)
    _ = _ := by ring

variable {P Q : BiPoly K} {Λ : ℝ} {n t : ℕ}

/-- **Resultant height bound** (§4 (5)). -/
theorem resultant_htLe (hP : ∀ j, HtLe (P.coeff j) Λ) (hQ : ∀ j, HtLe (Q.coeff j) Λ)
    (hPn : ∀ j, (P.coeff j).natDegree ≤ n) (hQn : ∀ j, (Q.coeff j).natDegree ≤ n)
    (hPt : P.natDegree ≤ t) (hQt : Q.natDegree ≤ t) :
    HtLe (resultant P Q) (elimC K t * (Λ + n + 1)) ∧
      (resultant P Q).natDegree ≤ 2 * t * n := by
  have hΛ : 0 ≤ Λ := (hP 0).nonneg
  obtain ⟨h1, h2⟩ := resultant_htLe_aux hΛ hP hQ hPn hQn P.natDegree Q.natDegree
  refine ⟨h1.mono (bound_le_elimC hΛ hPt hQt), h2.trans ?_⟩
  exact Nat.mul_le_mul_right _ (by omega)

lemma ev2_mul (A B : BiPoly K) (x y : K) : ev2 (A * B) x y = ev2 A x y * ev2 B x y := by
  simp [ev2, Polynomial.map_mul]

lemma ev2_add (A B : BiPoly K) (x y : K) : ev2 (A + B) x y = ev2 A x y + ev2 B x y := by
  simp [ev2, Polynomial.map_add]

lemma ev2_C (r : K[X]) (x y : K) : ev2 (Polynomial.C r) x y = r.eval x := by
  simp [ev2]

/-- **Common factor step** (§5): a large-height common zero forces `P ∣ Q`. -/
theorem dvd_of_common_zero (hP : ∀ j, HtLe (P.coeff j) Λ) (hQ : ∀ j, HtLe (Q.coeff j) Λ)
    (hPn : ∀ j, (P.coeff j).natDegree ≤ n) (hQn : ∀ j, (Q.coeff j).natDegree ≤ n)
    (hPt : P.natDegree ≤ t) (hQt : Q.natDegree ≤ t)
    (hirr : Irreducible P) (hdeg : 0 < P.natDegree) {x y : K}
    (hx : elimC' K t * (Λ + n + 1) < Height.logHeight₁ x)
    (hPxy : ev2 P x y = 0) (hQxy : ev2 Q x y = 0) : P ∣ Q := by
  have hΛ : 0 ≤ Λ := (hP 0).nonneg
  obtain ⟨hRh, hRd⟩ := resultant_htLe hP hQ hPn hQn hPt hQt
  obtain ⟨A, B, -, -, hAB⟩ :=
    exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl hdeg.ne')
  have hRx : (resultant P Q).eval x = 0 := by
    have := congrArg (fun F => ev2 F x y) hAB
    simp only [ev2_add, ev2_mul, ev2_C, hPxy, hQxy, zero_mul, add_zero] at this
    exact this.symm
  have hR : resultant P Q = 0 := by
    by_contra hne
    have hb := hRh.logHeight_root_le hne hRx
    have hlog : log ((resultant P Q).natDegree : ℝ) ≤ 2 * t * n := by
      refine (log_le_self (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast hRd
    have hr : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have h3 : Module.finrank ℚ K * log ((resultant P Q).natDegree : ℝ) ≤
        2 * Module.finrank ℚ K * t * (Λ + n + 1) := by
      have := mul_le_mul_of_nonneg_left hlog hr
      have : (2 : ℝ) * t * n ≤ 2 * t * (Λ + n + 1) := by nlinarith
      nlinarith
    have : Height.logHeight₁ x ≤ elimC' K t * (Λ + n + 1) := by
      unfold elimC'; nlinarith
    linarith
  -- pass to the fraction field
  set F := FractionRing K[X]
  have hinj : Function.Injective (algebraMap K[X] F) := IsFractionRing.injective _ _
  have hRF : resultant (P.map (algebraMap K[X] F)) (Q.map (algebraMap K[X] F)) = 0 := by
    have e := resultant_map_map P Q P.natDegree Q.natDegree (algebraMap K[X] F)
    rw [← natDegree_map_eq_of_injective hinj P, ← natDegree_map_eq_of_injective hinj Q] at e
    rw [e]
    have : resultant P Q (P.map (algebraMap K[X] F)).natDegree
        (Q.map (algebraMap K[X] F)).natDegree = resultant P Q := by
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
    rw [this, hR, map_zero]
  have hnc := ((resultant_eq_zero_iff).1 hRF).2
  have hprim := hirr.isPrimitive hdeg.ne'
  have hirrF := (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have hdvdF : P.map (algebraMap K[X] F) ∣ Q.map (algebraMap K[X] F) := by
    by_contra h
    exact hnc ((hirrF.coprime_iff_not_dvd).2 h)
  exact hprim.dvd_of_fraction_map_dvd_fraction_map hdvdF

end Astra.Fourier

#print axioms Astra.Fourier.resultant_htLe
#print axioms Astra.Fourier.dvd_of_common_zero
