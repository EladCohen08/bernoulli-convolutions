import Astra.Fourier.Linear

/-!
# Section 5 for `K₁ = 1`: a common linear factor, and the contradiction

Given two auxiliary polynomials vanishing at `(x, y)` — `P₁` of `Y`-degree `≤ 1` and `P₂` of
`Y`-degree `≤ t₂` and `X`-degree `≤ e₂` — we extract the reduced linear factor
`R₀ = a₁ Y + a₀` of `P₁` (with `a₁` monic), show `R₀(x,y) = 0`, show that `P₂` vanishes at the
rational function `-a₀/a₁` (via the resultant-type polynomial `Q`, which vanishes at `x`, hence
identically), deduce `a₁ ∣ lead_Y P₂` so `deg a₁ ≤ e₂`, and conclude with the second bullet
and the case `k = 1` of Section 6.

All height losses are collected in the single budget
`Ω = 20 (t₂+1)³ (Λ + [K:ℚ] N) + [K:ℚ] Λ_C + d₀ log M`.
-/

noncomputable section

open Polynomial NumberField Real

set_option linter.unusedSectionVars false

namespace Astra.Fourier

variable {K : Type*} [Field K] [NumberField K]

namespace HtLe

variable {p q : K[X]} {Λ Λ' : ℝ}

/-- Products with the crude counting loss `[K:ℚ]·d`. -/
lemma mul' {d : ℕ} (hd : p.natDegree ≤ d) (hp : HtLe p Λ) (hq : HtLe q Λ') :
    HtLe (p * q) (Λ + Λ' + Module.finrank ℚ K * d) := by
  refine (hp.mul hd hq).mono ?_
  have := log_succ_le (d : ℝ) (Nat.cast_nonneg d)
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (Module.finrank ℚ K) : (0:ℝ) ≤ _)
  linarith

/-- Sums with the crude loss `[K:ℚ]`. -/
lemma add' (hp : HtLe p Λ) (hq : HtLe q Λ') :
    HtLe (p + q) (Λ + Λ' + Module.finrank ℚ K) := by
  refine (hp.add hq).mono ?_
  have : log 2 ≤ 1 := by have := log_succ_le 1 zero_le_one; norm_num at this; linarith
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (Module.finrank ℚ K) : (0:ℝ) ≤ _)
  linarith

/-- Powers with crude losses. -/
lemma pow' {N t j : ℕ} (hd : p.natDegree ≤ N) (hp : HtLe p Λ) (hj : j ≤ t) :
    HtLe (p ^ j) (t * (Λ + Module.finrank ℚ K * (t * N))) := by
  refine (hp.pow hd j).mono ?_
  have hΛ := hp.nonneg
  have hF : (0:ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hjr : (j : ℝ) ≤ t := by exact_mod_cast hj
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : log ((j : ℝ) * N + 1) ≤ t * N := by
    refine (log_succ_le _ (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right hjr hN
  have h2 : Λ + Module.finrank ℚ K * log ((j : ℝ) * N + 1) ≤
      Λ + Module.finrank ℚ K * (t * N) := by
    have := mul_le_mul_of_nonneg_left h1 hF; linarith
  have h0 : 0 ≤ Λ + Module.finrank ℚ K * log ((j : ℝ) * N + 1) := by
    have : 0 ≤ log ((j : ℝ) * N + 1) := log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    positivity
  exact mul_le_mul hjr h2 h0 (by positivity)

end HtLe

/-! ### Arithmetic of the budget -/

lemma budget_Θ {Λs F N t : ℝ} (hΛs : 0 ≤ Λs) (hF : 1 ≤ F) (hN : 1 ≤ N) (ht : 0 ≤ t) :
    Λs + 2 * t * ((2 * Λs + 4 * F * N) + F * (t * N)) + F * (t * N) + F * N ≤
      (1 + 9 * t + 2 * t ^ 2) * (Λs + F * N) := by
  have hFN : 0 ≤ F * N := by nlinarith
  have e : Λs + 2 * t * ((2 * Λs + 4 * F * N) + F * (t * N)) + F * (t * N) + F * N =
      (1 + 4 * t) * Λs + (1 + 9 * t + 2 * t ^ 2) * (F * N) := by ring
  rw [e]
  have : (1 + 4 * t) * Λs ≤ (1 + 9 * t + 2 * t ^ 2) * Λs :=
    mul_le_mul_of_nonneg_right (by nlinarith) hΛs
  nlinarith

lemma budget_Q {Λs F N t Θ : ℝ} (hΛs : 0 ≤ Λs) (hF : 1 ≤ F) (hN : 1 ≤ N) (ht : 0 ≤ t)
    (hΘ : Θ ≤ (1 + 9 * t + 2 * t ^ 2) * (Λs + F * N)) :
    2 * ((t + 1) * (Θ + F)) + F * ((t + 1) * N) ≤ 13 * (t + 1) ^ 3 * (Λs + F * N) := by
  set U := Λs + F * N with hU
  have hFU : F ≤ U := by nlinarith
  have hFNU : F * N ≤ U := by linarith
  have hU0 : 0 ≤ U := by linarith
  have h1 : (t + 1) * (Θ + F) ≤ (t + 1) * ((2 + 9 * t + 2 * t ^ 2) * U) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h2 : F * ((t + 1) * N) ≤ (t + 1) * U := by
    have : F * ((t + 1) * N) = (t + 1) * (F * N) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hFNU (by linarith)
  have h3 : (t + 1) * U * (5 + 18 * t + 4 * t ^ 2) ≤ (t + 1) * U * (13 * (t + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

lemma cube_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ (t + 1) ^ 3 := one_le_pow₀ (by linarith)

namespace CoreData

variable (C : CoreData K)

theorem linear_contra {P1 P2 : BiPoly K} {t2 e2 N : ℕ} {Λs : ℝ}
    (hP1 : P1 ≠ 0) (hP1d : P1.natDegree ≤ 1) (hv1 : ev2 P1 C.x C.y = 0)
    (hP2 : P2 ≠ 0) (hP2d : P2.natDegree ≤ t2) (hv2 : ev2 P2 C.x C.y = 0)
    (hd1 : ∀ j, (P1.coeff j).natDegree ≤ N) (hd2 : ∀ j, (P2.coeff j).natDegree ≤ e2)
    (he2 : e2 ≤ N) (hfd : C.f.natDegree ≤ N) (hN : 1 ≤ N)
    (hH1 : ∀ j, HtLe (P1.coeff j) Λs) (hH2 : ∀ j, HtLe (P2.coeff j) Λs) (hHf : HtLe C.f Λs)
    (hgap : 1 ≤ C.w0 (C.f.eval C.x - C.y))
    (hBa : 20 * (t2 + 1) ^ 3 * (Λs + Module.finrank ℚ K * N) + Module.finrank ℚ K * C.Λ +
      C.d0 * logM C.α < C.G * (logM C.α - log (C.w0 C.α)))
    (hBb : 20 * (t2 + 1) ^ 3 * (Λs + Module.finrank ℚ K * N) + Module.finrank ℚ K * C.Λ +
      C.d0 * logM C.α < C.G * (C.n * log (C.w0 C.α) - e2 * logM C.α)) : False := by
  classical
  set F : ℝ := (Module.finrank ℚ K : ℝ) with hF_def
  set U : ℝ := Λs + F * N with hU_def
  have hF1 : 1 ≤ F := by
    rw [hF_def]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hΛs : 0 ≤ Λs := hHf.nonneg
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hFN : F ≤ F * N := le_mul_of_one_le_right (by linarith) hNr
  have hFU : F * N ≤ U := by linarith
  have hlogM : 0 ≤ logM C.α := logM_nonneg C.α
  have hlαr := C.log_αr_pos
  have hΛC := C.hΛ
  have hd0 : (0 : ℝ) ≤ C.d0 := Nat.cast_nonneg _
  have ht2 : (0 : ℝ) ≤ t2 := Nat.cast_nonneg _
  have hG : (0 : ℝ) ≤ C.G := Nat.cast_nonneg _
  have hcube : 1 ≤ ((t2 : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  -- the budget for nonvanishing at `x`
  have hGM : ∀ B : ℝ, B ≤ 20 * U → B < C.G * logM C.α := by
    intro B hB
    have h1 : C.G * (logM C.α - log (C.w0 C.α)) ≤ C.G * logM C.α :=
      mul_le_mul_of_nonneg_left (by linarith) hG
    have h2 : 20 * U ≤ 20 * ((t2 : ℝ) + 1) ^ 3 * U := by nlinarith
    have h3 : 0 ≤ F * C.Λ := by positivity
    have h4 : 0 ≤ (C.d0 : ℝ) * logM C.α := by positivity
    linarith
  set A1 := P1.coeff 1
  set A0 := P1.coeff 0
  have hev1 : ev2 P1 C.x C.y = A1.eval C.x * C.y + A0.eval C.x := by
    rw [ev2_eq_sum P1 hP1d]; simp [Finset.sum_range_succ, A1, A0]; ring
  have hP1eq : P1 = Polynomial.C A1 * X + Polynomial.C A0 := eq_X_add_C_of_natDegree_le_one hP1d
  -- Step 1: `A₁ ≠ 0`
  have hA1 : A1 ≠ 0 := by
    intro h
    have hA0 : A0 ≠ 0 := by
      intro h0; apply hP1; rw [hP1eq, h, h0]; simp
    have hx := C.eval_ne_zero (hH1 0) hA0 (hd1 0) (hGM _ (by linarith))
    apply hx
    rw [hev1, h] at hv1; simpa using hv1
  -- Step 2: the reduced linear factor
  obtain ⟨g, a1, a0, hg1, hg0, hcop, hmon⟩ := exists_monic_factor A1 A0 hA1
  have hg_ne : g ≠ 0 := by rintro rfl; rw [zero_mul] at hg1; exact hA1 hg1
  have ha1_ne : a1 ≠ 0 := hmon.ne_zero
  have hHg : HtLe g (Λs + 0 + F * (2 * N)) :=
    HtLe.of_dvd (p := A1) (g := a1) (q := g) (by rw [hg1, mul_comm]) hA1 (hd1 1) (hH1 1)
      (by rw [hmon.leadingCoeff, Height.logHeight₁_one])
  set Λa : ℝ := 2 * Λs + 4 * F * N with hΛa_def
  have hHa1 : HtLe a1 Λa := (HtLe.of_dvd hg1 hA1 (hd1 1) (hH1 1) (hHg.coeff _)).mono
    (le_of_eq (by ring))
  have hHa0 : HtLe a0 Λa := by
    by_cases hA0 : A0 = 0
    · have : a0 = 0 := by
        rw [hA0] at hg0
        exact (mul_eq_zero.mp hg0.symm).resolve_left hg_ne
      rw [this]; exact HtLe.zero.mono (by positivity)
    · exact (HtLe.of_dvd hg0 hA0 (hd1 0) (hH1 0) (hHg.coeff _)).mono (le_of_eq (by ring))
  have hΛa0 : 0 ≤ Λa := hHa1.nonneg
  have hdega1 : a1.natDegree ≤ N :=
    (natDegree_le_of_dvd ⟨g, by rw [hg1, mul_comm]⟩ hA1).trans (hd1 1)
  have hdega0 : a0.natDegree ≤ N := by
    by_cases hA0 : A0 = 0
    · have : a0 = 0 := by
        rw [hA0] at hg0
        exact (mul_eq_zero.mp hg0.symm).resolve_left hg_ne
      rw [this, natDegree_zero]; exact Nat.zero_le _
    · exact (natDegree_le_of_dvd ⟨g, by rw [hg0, mul_comm]⟩ hA0).trans (hd1 0)
  have hdegg : g.natDegree ≤ N := (natDegree_le_of_dvd ⟨a1, hg1⟩ hA1).trans (hd1 1)
  -- Step 3: `g(x) ≠ 0`, `a₁(x) ≠ 0`, hence `R₀(x, y) = 0`
  have hgx : g.eval C.x ≠ 0 := C.eval_ne_zero hHg hg_ne hdegg (hGM _ (by linarith))
  have ha1x : a1.eval C.x ≠ 0 := C.eval_ne_zero hHa1 ha1_ne hdega1 (hGM _ (by linarith))
  have hR : a1.eval C.x * C.y + a0.eval C.x = 0 := by
    have h : g.eval C.x * (a1.eval C.x * C.y + a0.eval C.x) = 0 := by
      rw [hev1, hg1, hg0, eval_mul, eval_mul] at hv1; linear_combination hv1
    exact (mul_eq_zero.mp h).resolve_left hgx
  -- Step 4: the polynomial `Q = a₁^{d₂} P₂(X, -a₀/a₁)` vanishes identically
  set d2 := P2.natDegree with hd2_def
  set term : ℕ → K[X] := fun j => P2.coeff j * ((-a0) ^ j * a1 ^ (d2 - j)) with hterm
  set Q : K[X] := ∑ j ∈ Finset.range (d2 + 1), term j with hQ_def
  have hQx : Q.eval C.x = a1.eval C.x ^ d2 * ev2 P2 C.x C.y := by
    rw [ev2_eq_sum P2 le_rfl, Finset.mul_sum, hQ_def, eval_finsetSum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ d2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hterm, eval_mul, eval_pow, eval_neg]
    have e1 : -a0.eval C.x = a1.eval C.x * C.y := by linear_combination -hR
    rw [e1, mul_pow]
    have e2 : a1.eval C.x ^ d2 = a1.eval C.x ^ j * a1.eval C.x ^ (d2 - j) := by
      rw [← pow_add]; congr 1; omega
    rw [e2]; ring
  set Θ : ℝ := Λs + 2 * t2 * (Λa + F * (t2 * N)) + F * (t2 * N) + F * N with hΘ_def
  have hterm_ht : ∀ j ∈ Finset.range (d2 + 1), HtLe (term j) Θ := by
    intro j hj
    have hj' : j ≤ t2 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hP2d
    have hneg : (-a0).natDegree ≤ N := by rw [natDegree_neg]; exact hdega0
    have h1 := HtLe.pow' hneg hHa0.neg hj'
    have h2 := HtLe.pow' (t := t2) (j := d2 - j) hdega1 hHa1 (by omega)
    have hdeg1 : ((-a0) ^ j).natDegree ≤ t2 * N :=
      natDegree_pow_le.trans (by rw [natDegree_neg]; exact Nat.mul_le_mul hj' hdega0)
    have h3 := HtLe.mul' hdeg1 h1 h2
    have h4 := HtLe.mul' (hd2 j) (hH2 j) h3
    refine h4.mono ?_
    have he2r : (e2 : ℝ) ≤ N := by exact_mod_cast he2
    have : F * e2 ≤ F * N := mul_le_mul_of_nonneg_left he2r (by linarith)
    push_cast
    rw [hΘ_def]
    linarith
  have hHQ := (HtLe.sum (Finset.range (d2 + 1)) term (fun _ => Θ) hterm_ht).mono
    (Λ' := ((t2 : ℝ) + 1) * (Θ + F)) (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hd2r : ((d2 : ℝ) + 1) ≤ t2 + 1 := by
        have : (d2 : ℝ) ≤ t2 := by exact_mod_cast hP2d
        linarith
      have hΘ0 : 0 ≤ Θ := (hterm_ht 0 (by simp)).nonneg
      have hl2 : log 2 ≤ 1 := by have := log_succ_le 1 zero_le_one; norm_num at this; linarith
      have hF0 : 0 ≤ F := by linarith
      have e1 : F * log 2 ≤ F := by
        have := mul_le_mul_of_nonneg_left hl2 hF0; linarith
      have e2 : ((d2 : ℝ) + 1) * Θ ≤ ((t2 : ℝ) + 1) * Θ := mul_le_mul_of_nonneg_right hd2r hΘ0
      have e3 : ((d2 : ℝ) + 1) * (F * log 2) ≤ ((t2 : ℝ) + 1) * F :=
        mul_le_mul hd2r e1 (by have := log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity)
          (by linarith)
      push_cast
      linarith)
  have hQdeg : Q.natDegree ≤ (t2 + 1) * N := by
    refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
    have hj' : j ≤ d2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine natDegree_mul_le.trans ?_
    have a := hd2 j
    have b : ((-a0) ^ j * a1 ^ (d2 - j)).natDegree ≤ j * N + (d2 - j) * N := by
      refine natDegree_mul_le.trans (add_le_add ?_ ?_)
      · exact natDegree_pow_le.trans (by rw [natDegree_neg]; exact Nat.mul_le_mul_left _ hdega0)
      · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hdega1)
    have c : j * N + (d2 - j) * N = d2 * N := by rw [← add_mul, Nat.add_sub_cancel' hj']
    have d : d2 * N ≤ t2 * N := Nat.mul_le_mul_right _ hP2d
    have e : (t2 + 1) * N = N + t2 * N := by ring
    omega
  have hQ0 : Q = 0 := by
    by_contra hQ
    refine C.eval_ne_zero hHQ hQ hQdeg ?_ (by rw [hQx, hv2, mul_zero])
    -- budget
    have hΘ := budget_Θ hΛs hF1 hNr ht2
    have h1 := budget_Q hΛs hF1 hNr ht2 (Θ := Θ) (by rw [hΘ_def]; exact hΘ)
    have h2 : C.G * (logM C.α - log (C.w0 C.α)) ≤ C.G * logM C.α :=
      mul_le_mul_of_nonneg_left (by linarith) hG
    have h3 : 0 ≤ F * C.Λ := by positivity
    have h4 : 0 ≤ (C.d0 : ℝ) * logM C.α := by positivity
    have hU0 : 0 ≤ U := by positivity
    have h5 : 13 * ((t2 : ℝ) + 1) ^ 3 * U ≤ 20 * ((t2 : ℝ) + 1) ^ 3 * U :=
      mul_le_mul_of_nonneg_right (by linarith) hU0
    push_cast
    linarith
  -- Step 5: `a₁ ∣ lead_Y P₂`, so `deg a₁ ≤ e₂`
  have hdvd : a1 ∣ P2.leadingCoeff := by
    have hsplit : Q = (∑ j ∈ Finset.range d2, term j) + term d2 := Finset.sum_range_succ _ _
    have hlow : a1 ∣ ∑ j ∈ Finset.range d2, term j := by
      refine Finset.dvd_sum (fun j hj => ?_)
      have hj' : j < d2 := Finset.mem_range.mp hj
      simp only [hterm]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self a1 (by omega)) _) _
    have htop : a1 ∣ term d2 := by
      have : term d2 = -(∑ j ∈ Finset.range d2, term j) := by
        rw [hQ0] at hsplit; linear_combination -hsplit
      rw [this]; exact (dvd_neg).mpr hlow
    simp only [hterm, Nat.sub_self, pow_zero, mul_one] at htop
    have hc : IsCoprime a1 ((-a0) ^ d2) := hcop.neg_right.pow_right
    exact hc.dvd_of_dvd_mul_right htop
  have hD1 : a1.natDegree ≤ e2 :=
    (natDegree_le_of_dvd hdvd (leadingCoeff_ne_zero.mpr hP2)).trans (hd2 _)
  -- Step 6: `T = a₁ f + a₀` vanishes to order `n` (second bullet)
  set T := a1 * C.f + a0 with hT_def
  have hTx : T.eval C.x = a1.eval C.x * (C.f.eval C.x - C.y) := by
    rw [hT_def, eval_add, eval_mul]; linear_combination hR
  have hTx' : T.eval C.x = a1.eval C.x * (C.x ^ C.n * C.z) := by
    rw [hTx]; congr 1; exact C.hxyz
  have hHT : HtLe T (Λa + Λs + F * N + Λa + F) := (HtLe.mul' hdega1 hHa1 hHf).add' hHa0
  have hTd : T.natDegree ≤ 2 * N := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by omega))
    exact natDegree_mul_le.trans (by omega)
  have hdivT : X ^ C.n ∣ T := by
    refine C.X_pow_dvd hHT hHa1 hTd (by omega) hTx' ?_
    have hl : log (2 * (((2 * N : ℕ) : ℝ) + 1)) ≤ 5 * N := by
      push_cast
      have := log_succ_le (4 * (N : ℝ) + 1) (by positivity)
      have e : 2 * (2 * (N : ℝ) + 1) = 4 * N + 1 + 1 := by ring
      rw [e]; linarith
    have hl' : F * log (2 * (((2 * N : ℕ) : ℝ) + 1)) ≤ 5 * U := by
      have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ F); linarith
    have hU0 : 0 ≤ U := by positivity
    have h5 : 19 * U ≤ 20 * ((t2 : ℝ) + 1) ^ 3 * U :=
      mul_le_mul_of_nonneg_right (by linarith) hU0
    have e1 : Λa ≤ 4 * U := by rw [hΛa_def]; linarith
    have e2 : F * (log (2 * (((2 * N : ℕ) : ℝ) + 1)) + C.Λ) =
      F * log (2 * (((2 * N : ℕ) : ℝ) + 1)) + F * C.Λ := by ring
    rw [e2]
    linarith
  -- Step 7: Section 6 with `k = 1`
  refine C.linear_final hHa1 hD1 hHT hTd hdivT hTx hgap ha1x ?_
  have hl1 : log (((2 * N : ℕ) : ℝ) + 1) ≤ 2 * N := by
    have := log_succ_le (((2 * N : ℕ) : ℝ)) (by positivity); push_cast at this ⊢; linarith
  have hl2 : log ((e2 : ℝ) + 1) ≤ N := by
    have := log_succ_le (e2 : ℝ) (by positivity)
    have : (e2 : ℝ) ≤ N := by exact_mod_cast he2
    linarith
  have hl : F * (log (((2 * N : ℕ) : ℝ) + 1) + log ((e2 : ℝ) + 1)) ≤ 3 * U := by
    have := mul_le_mul_of_nonneg_left (add_le_add hl1 hl2) (by linarith : 0 ≤ F); linarith
  have hU0 : 0 ≤ U := by positivity
  have h5 : 17 * U ≤ 20 * ((t2 : ℝ) + 1) ^ 3 * U :=
    mul_le_mul_of_nonneg_right (by linarith) hU0
  have h3 : 0 ≤ F * C.Λ := by positivity
  have h4 : 0 ≤ (C.d0 : ℝ) * logM C.α := by positivity
  have e1 : Λa ≤ 4 * U := by rw [hΛa_def]; linarith
  linarith

end CoreData

end Astra.Fourier
