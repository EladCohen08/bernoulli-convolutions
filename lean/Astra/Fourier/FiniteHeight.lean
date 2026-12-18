import Astra.Fourier.Main

/-!
# The finite half of the height–Mahler identity

For `F ∈ ℤ[X]` irreducible with real root `α` and `K = ℚ⟮α⟯`:
`log (lead F) ≤ ∑_{v ∤ ∞} log⁺ |α|_v`.

* Gauss: if `u α^j ∈ 𝓞_K` for `j ≤ h` then `c^h ∣ N(u)` — since
  `∏_σ σ(u) (Y - σα)^h = N(u) (F/c)^h` has algebraic-integer rational coefficients and `F^h` is
  primitive;
* class group: `I = (c, cα)` has `I^h = (x)` for `h` the class number; `u = c^h / x`;
* every `z ∈ I^h` has `|z|_v ≤ (|c|_v max(1,|α|_v))^h`; the product formula for `x` and `c`
  then gives `|c|^h ≤ ∏_v max(1,|α|_v)^h`.
-/

noncomputable section

open Polynomial NumberField Real IntermediateField

set_option linter.unusedSectionVars false

namespace Astra.Fourier

/-- A rational number that is an algebraic integer in `ℂ` is an integer. -/
lemma int_of_rat_integral {q : ℚ} (h : IsIntegral ℤ (q : ℂ)) : ∃ m : ℤ, (m : ℚ) = q :=
  IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp h)

/-- If `r P` has integer coefficients and `P` is primitive, then `r` is an integer. -/
lemma rat_int_of_primitive {r : ℚ} {P : ℤ[X]} (hP : P.IsPrimitive)
    (h : ∀ k, ∃ m : ℤ, (m : ℚ) = r * P.coeff k) : ∃ m : ℤ, (m : ℚ) = r := by
  have hq0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    rw [Int.gcd_comm]; exact_mod_cast this
  have hdvd : ∀ k, (r.den : ℤ) ∣ P.coeff k := by
    intro k
    obtain ⟨m, hm⟩ := h k
    have e : (m : ℚ) * r.den = r.num * P.coeff k := by
      rw [hm]; nth_rewrite 1 [← Rat.num_div_den r]; field_simp
    have e' : m * (r.den : ℤ) = r.num * P.coeff k := by exact_mod_cast e
    exact hcop.dvd_of_dvd_mul_left ⟨m, by rw [← e', mul_comm]⟩
  have hu := hP (r.den : ℤ) ((C_dvd_iff_dvd_coeff _ _).mpr hdvd)
  have h1 : (r.den : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · have := r.den_pos; omega
  refine ⟨r.num, ?_⟩
  nth_rewrite 2 [← Rat.num_div_den r]
  have : (r.den : ℚ) = 1 := by exact_mod_cast h1
  rw [this, div_one]

lemma isPrimitive_pow {P : ℤ[X]} (hP : P.IsPrimitive) (h : ℕ) : (P ^ h).IsPrimitive := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ]; exact ih.mul hP

namespace AlgBase

variable {α : ℝ} {F : ℤ[X]} (hB : AlgBase α F)
include hB

lemma prod_emb_eq_roots {M : Type*} [CommMonoid M] (g : ℂ → M) :
    letI := hB.nf
    ∏ φ : ℚ⟮α⟯ →+* ℂ, g (φ (AdjoinSimple.gen ℚ α)) =
      ((F.map (Int.castRingHom ℂ)).roots.map g).prod := by
  have := hB.nf
  classical
  have hnd := hB.roots_nodup
  rw [show ((F.map (Int.castRingHom ℂ)).roots.map g).prod =
      ∏ z ∈ (F.map (Int.castRingHom ℂ)).roots.toFinset, g z by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]]
  refine Finset.prod_bij (fun φ _ => φ (AdjoinSimple.gen ℚ α)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro φ _
    rw [Multiset.mem_toFinset, mem_roots hB.map_complex_ne, IsRoot.def, eval_map]
    have := aeval_emb_eq_zero φ hB.aeval_gen
    rw [aeval_def] at this
    exact this
  · intro φ _ ψ _ h
    exact hB.ringHom_ext h
  · intro z hz
    rw [Multiset.mem_toFinset, hB.roots_eq] at hz
    have hz' : aeval z (minpoly ℚ (adjoin.powerBasis hB.isIntegral).gen) = 0 := by
      rw [adjoin.powerBasis_gen, minpoly_gen]; exact (mem_aroots.mp hz).2
    refine ⟨((adjoin.powerBasis hB.isIntegral).lift z hz').toRingHom, Finset.mem_univ _, ?_⟩
    show ((adjoin.powerBasis hB.isIntegral).lift z hz') (AdjoinSimple.gen ℚ α) = z
    rw [← adjoin.powerBasis_gen hB.isIntegral]
    exact (adjoin.powerBasis hB.isIntegral).lift_gen z hz'

lemma norm_eq_prod_emb (u : ℚ⟮α⟯) :
    letI := hB.nf
    ((Algebra.norm ℚ u : ℚ) : ℂ) = ∏ φ : ℚ⟮α⟯ →+* ℂ, φ u := by
  have := hB.nf
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ u
  rw [show ((Algebra.norm ℚ u : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ u) from rfl, h]
  exact (Fintype.prod_equiv (RingHom.equivRatAlgHom ℚ⟮α⟯ ℂ) (fun φ : ℚ⟮α⟯ →+* ℂ => φ u)
    (fun σ : ℚ⟮α⟯ →ₐ[ℚ] ℂ => σ u) (fun _ => rfl)).symm

lemma map_complex_eq_prod :
    F.map (Int.castRingHom ℂ) = Polynomial.C (F.leadingCoeff : ℂ) *
      ((F.map (Int.castRingHom ℂ)).roots.map (fun z => X - Polynomial.C z)).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F.map (Int.castRingHom ℂ)))
  rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int] at h
  rw [eq_intCast] at h
  exact h.symm

/-- **Gauss**: if `u α^j` is integral for `j ≤ h`, then `N(u) = m c^h` with `m ∈ ℤ`. -/
theorem gauss_norm (u : ℚ⟮α⟯) (h : ℕ)
    (hu : ∀ j ≤ h, IsIntegral ℤ (u * (AdjoinSimple.gen ℚ α) ^ j)) :
    letI := hB.nf
    ∃ m : ℤ, (m : ℚ) * (F.leadingCoeff : ℚ) ^ h = Algebra.norm ℚ u := by
  have := hB.nf
  set a := AdjoinSimple.gen ℚ α with ha
  set R := ((F.map (Int.castRingHom ℂ)).roots.map (fun z => X - Polynomial.C z)).prod with hR
  set P : ℂ[X] := ∏ φ : ℚ⟮α⟯ →+* ℂ, Polynomial.C (φ u) * (X - Polynomial.C (φ a)) ^ h with hP
  have hprod : ∏ φ : ℚ⟮α⟯ →+* ℂ, (X - Polynomial.C (φ a)) = R :=
    hB.prod_emb_eq_roots (fun z => X - Polynomial.C z)
  have hP1 : P = Polynomial.C ((Algebra.norm ℚ u : ℚ) : ℂ) * R ^ h := by
    rw [hP, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow, hprod, hB.norm_eq_prod_emb]
  -- integrality of the coefficients of `P`
  set S := integralClosure ℤ ℂ
  have hlift : P ∈ lifts (S.val : S →ₐ[ℤ] ℂ).toRingHom := by
    rw [hP]
    refine Subsemiring.prod_mem _ (fun φ _ => ?_)
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [sub_eq_add_neg, ← map_neg, coeff_C_mul, coeff_X_add_C_pow]
    have hint : IsIntegral ℤ (φ u * ((-φ a) ^ (h - n) * (h.choose n : ℂ))) := by
      by_cases hn : n ≤ h
      · have h1 : φ u * ((-φ a) ^ (h - n) * (h.choose n : ℂ)) =
            ((-1) ^ (h - n) * (h.choose n : ℤ) : ℤ) * φ (u * a ^ (h - n)) := by
          rw [map_mul, map_pow, neg_pow]; push_cast; ring
        rw [h1]
        refine IsIntegral.mul isIntegral_algebraMap ?_
        exact (hu (h - n) (Nat.sub_le _ _)).map φ.toIntAlgHom
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp only [CharP.cast_eq_zero, mul_zero]; exact isIntegral_zero
    exact ⟨⟨_, hint⟩, rfl⟩
  have hPint : ∀ k, IsIntegral ℤ (P.coeff k) := by
    intro k
    obtain ⟨⟨y, hy⟩, hyk⟩ := (lifts_iff_coeff_lifts P).mp hlift k
    rw [← hyk]; exact hy
  -- `c^h P = N(u) F^h`
  have hFR := hB.map_complex_eq_prod
  have hc0 : (F.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hB.ne_zero
  have hcoeff : ∀ k, P.coeff k = (((Algebra.norm ℚ u) * (F ^ h).coeff k /
      (F.leadingCoeff : ℚ) ^ h : ℚ) : ℂ) := by
    intro k
    have hc : ((F.leadingCoeff : ℂ)) ^ h ≠ 0 := by exact_mod_cast pow_ne_zero h hc0
    have e1 : Polynomial.C ((F.leadingCoeff : ℂ) ^ h) * P =
        Polynomial.C ((Algebra.norm ℚ u : ℚ) : ℂ) * (F ^ h).map (Int.castRingHom ℂ) := by
      rw [hP1, Polynomial.map_pow, hFR, mul_pow, ← C_pow]; ring
    have e2 := congrArg (fun p => p.coeff k) e1
    simp only [coeff_C_mul, coeff_map, eq_intCast] at e2
    push_cast
    field_simp
    rw [mul_comm]; exact e2
  have hm : ∀ k, ∃ m : ℤ, (m : ℚ) = (Algebra.norm ℚ u / (F.leadingCoeff : ℚ) ^ h) *
      (F ^ h).coeff k := by
    intro k
    obtain ⟨m, hm⟩ := int_of_rat_integral (by rw [← hcoeff]; exact hPint k)
    exact ⟨m, by rw [hm]; ring⟩
  obtain ⟨m, hm'⟩ := rat_int_of_primitive (isPrimitive_pow hB.isPrimitive h) hm
  exact ⟨m, by rw [hm']; field_simp⟩

end AlgBase

section ClassGroup

variable {K : Type*} [Field K] [NumberField K]

/-- Some power (the class number) of a nonzero ideal of `𝓞 K` is principal. -/
lemma exists_pow_eq_span (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ x : 𝓞 K, I ^ classNumber K = Ideal.span {x} := by
  have hI0 : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  have h1 := pow_card_eq_one (x := ClassGroup.mk0 ⟨I, hI0⟩)
  rw [← map_pow] at h1
  have h2 : ClassGroup.mk0 ⟨I ^ classNumber K, pow_mem hI0 _⟩ = 1 := by
    rw [← h1]; rfl
  obtain ⟨x, hx⟩ := ((ClassGroup.mk0_eq_one_iff _).mp h2).principal
  exact ⟨x, by rw [hx]⟩

lemma finitePlace_coe_le_one (v : FinitePlace K) (z : 𝓞 K) : v (z : K) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal z

/-- Elements of `I^n` with `I = (c, b)`: `v z ≤ B^n` whenever `v c, v b ≤ B`. -/
lemma finitePlace_le_of_mem_pow (v : FinitePlace K) (c b : 𝓞 K) {B : ℝ} (hB : 0 ≤ B)
    (hc : v (c : K) ≤ B) (hb : v (b : K) ≤ B) (n : ℕ) :
    ∀ z ∈ Ideal.span {c, b} ^ n, v (z : K) ≤ B ^ n := by
  have hI : ∀ z ∈ Ideal.span ({c, b} : Set (𝓞 K)), v (z : K) ≤ B := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact hc
      · exact hb
    | zero => simpa using hB
    | add x y _ _ hx hy =>
      rw [show ((x + y : 𝓞 K) : K) = (x : K) + y from rfl]
      exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, show ((r * x : 𝓞 K) : K) = (r : K) * x from rfl, map_mul]
      calc v (r : K) * v (x : K) ≤ 1 * B :=
            mul_le_mul (finitePlace_coe_le_one v r) hx (by positivity) zero_le_one
        _ = B := one_mul B
  induction n with
  | zero =>
    intro z _
    simpa using finitePlace_coe_le_one v z
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun p hp q hq => ?_) (fun x y hx hy => ?_)
    · rw [show ((p * q : 𝓞 K) : K) = (p : K) * q from rfl, map_mul, pow_succ]
      exact mul_le_mul (ih p hp) (hI q hq) (by positivity) (by positivity)
    · rw [show ((x + y : 𝓞 K) : K) = (x : K) + y from rfl]
      exact (FinitePlace.add_le v _ _).trans (max_le hx hy)

lemma hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => max 1 (v x)).HasFiniteMulSupport := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset (fun v hv => ?_)
  simp only [Function.mem_mulSupport] at hv ⊢
  intro h; exact hv (by rw [h, max_self])

end ClassGroup

namespace AlgBase

variable {α : ℝ} {F : ℤ[X]} (hB : AlgBase α F)
include hB

set_option maxHeartbeats 1000000 in
/-- **Finite half of the height–Mahler identity**: `|lead F| ≤ ∏_{v ∤ ∞} max(1, |α|_v)`. -/
theorem lead_le_finprod :
    letI := hB.nf
    |(F.leadingCoeff : ℝ)| ≤ ∏ᶠ v : FinitePlace ℚ⟮α⟯, max 1 (v (AdjoinSimple.gen ℚ α)) := by
  have := hB.nf
  set K := ℚ⟮α⟯
  set a : K := AdjoinSimple.gen ℚ α with ha
  set c : ℤ := F.leadingCoeff with hcdef
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hB.ne_zero
  have hcK : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := coeff_zero_eq_aeval_zero' (A := K) F
    rw [← h0, hB.aeval_gen, map_eq_zero_iff _ (algebraMap ℤ K).injective_int] at h1
    exact hB.coeff_zero_ne h1
  have hbI : IsIntegral ℤ ((c : K) * a) := by
    have := isIntegral_leadingCoeff_smul (p := F) (x := a) hB.aeval_gen
    rwa [zsmul_eq_mul] at this
  set cO : 𝓞 K := (c : 𝓞 K) with hcOdef
  set bO : 𝓞 K := ⟨(c : K) * a, hbI⟩ with hbOdef
  have hcO : (cO : K) = c := by
    rw [RingOfIntegers.coe_eq_algebraMap, hcOdef, map_intCast]
  have hbO : (bO : K) = c * a := rfl
  set I := Ideal.span ({cO, bO} : Set (𝓞 K)) with hIdef
  have hcI : cO ∈ I := Ideal.subset_span (by simp)
  have hbI' : bO ∈ I := Ideal.subset_span (by simp)
  have hcO0 : cO ≠ 0 := by
    intro h0; apply hcK; rw [← hcO, h0]; rfl
  have hI : I ≠ ⊥ := fun h0 => hcO0 (by rw [h0] at hcI; exact Ideal.mem_bot.mp hcI)
  obtain ⟨x, hx⟩ := exists_pow_eq_span I hI
  set h := classNumber K with hhdef
  have hpos : 0 < h := classNumber_pos K
  have hy : ∀ j ≤ h, ∃ r : 𝓞 K, (r : K) * x = (c : K) ^ h * a ^ j := by
    intro j hj
    have hmem : cO ^ (h - j) * bO ^ j ∈ I ^ h := by
      have e : I ^ h = I ^ (h - j) * I ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
      rw [e]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hcI _) (Ideal.pow_mem_pow hbI' _)
    rw [hx, Ideal.mem_span_singleton'] at hmem
    obtain ⟨r, hr⟩ := hmem
    refine ⟨r, ?_⟩
    have e : algebraMap (𝓞 K) K (r * x) = algebraMap (𝓞 K) K (cO ^ (h - j) * bO ^ j) := by
      rw [hr]
    rw [map_mul, map_mul, map_pow, map_pow, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      ← RingOfIntegers.coe_eq_algebraMap, hcO, hbO] at e
    rw [e, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have hx0 : (x : K) ≠ 0 := by
    obtain ⟨r, hr⟩ := hy 0 (Nat.zero_le _)
    intro h0; rw [h0, mul_zero, pow_zero, mul_one] at hr
    exact pow_ne_zero h hcK hr.symm
  set u : K := (c : K) ^ h / x with hudef
  have hu : ∀ j ≤ h, IsIntegral ℤ (u * a ^ j) := by
    intro j hj
    obtain ⟨r, hr⟩ := hy j hj
    have e : u * a ^ j = r := by
      rw [hudef, div_mul_eq_mul_div, ← hr]; field_simp
    rw [e, RingOfIntegers.coe_eq_algebraMap]
    exact RingOfIntegers.isIntegral_coe r
  obtain ⟨m, hm⟩ := hB.gauss_norm u h hu
  set d := Module.finrank ℚ K
  have hNc : Algebra.norm ℚ (c : K) = (c : ℚ) ^ d := by
    rw [show (c : K) = algebraMap ℚ K (c : ℚ) by simp, Algebra.norm_algebraMap]
  have hNx0 : Algebra.norm ℚ (x : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx0
  have hNu : Algebra.norm ℚ u = (c : ℚ) ^ (d * h) / Algebra.norm ℚ (x : K) := by
    have hux : u * x = (c : K) ^ h := by rw [hudef]; field_simp
    rw [eq_div_iff hNx0, ← map_mul, hux, map_pow, hNc, ← pow_mul]
  have key : (m : ℚ) * (c : ℚ) ^ h * Algebra.norm ℚ (x : K) = (c : ℚ) ^ (d * h) := by
    rw [hm, hNu]; field_simp
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : (c : ℚ) ^ (d * h) ≠ 0 := pow_ne_zero _ hcQ
    rw [← key] at this; simp at this
  have hNx : |Algebra.norm ℚ (x : K)| * |(c : ℚ)| ^ h ≤ |(c : ℚ)| ^ (d * h) := by
    have h1 : (1 : ℚ) ≤ |(m : ℚ)| := by exact_mod_cast Int.one_le_abs hm0
    have e := congrArg abs key
    rw [abs_mul, abs_mul, abs_pow, abs_pow] at e
    rw [← e]
    nlinarith [mul_nonneg (abs_nonneg (Algebra.norm ℚ (x : K))) (pow_nonneg (abs_nonneg (c : ℚ)) h)]
  -- the places
  set P := ∏ᶠ v : FinitePlace K, max 1 (v a) with hPdef
  have hv : ∀ v : FinitePlace K, v (x : K) ≤ (v (c : K) * max 1 (v a)) ^ h := by
    intro v
    have hvc : 0 ≤ v (c : K) := apply_nonneg _ _
    refine finitePlace_le_of_mem_pow v cO bO (by positivity) ?_ ?_ h x
      (by rw [hx]; exact Ideal.mem_span_singleton_self x)
    · rw [hcO]; exact le_mul_of_one_le_right hvc (le_max_left _ _)
    · rw [hbO, map_mul]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hvc
  have hfc := FinitePlace.hasFiniteMulSupport hcK
  have hfa := hasFiniteMulSupport_max_one ha0
  have hprod : ∏ᶠ v : FinitePlace K, v (x : K) ≤
      (∏ᶠ v : FinitePlace K, v (c : K)) ^ h * P ^ h := by
    rw [finprod_pow hfc, hPdef, finprod_pow hfa]
    rw [show (∏ᶠ i : FinitePlace K, i (c : K) ^ h) * ∏ᶠ i : FinitePlace K, max 1 (i a) ^ h =
      ∏ᶠ i : FinitePlace K, (i (c : K) ^ h * max 1 (i a) ^ h) from
      (finprod_mul_distrib (hfc.pow h) (hfa.pow h)).symm]
    refine finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hx0) (fun v => apply_nonneg _ _)
      ((hfc.pow h).mul (hfa.pow h)) (fun v => ?_)
    show v (x : K) ≤ v (c : K) ^ h * max 1 (v a) ^ h
    rw [← mul_pow]; exact hv v
  rw [FinitePlace.prod_eq_inv_abs_norm hx0, FinitePlace.prod_eq_inv_abs_norm hcK, hNc] at hprod
  have hP0 : 0 ≤ P := finprod_nonneg (fun v => le_trans zero_le_one (le_max_left _ _))
  set A : ℝ := |((Algebra.norm ℚ (x : K) : ℚ) : ℝ)| with hA
  set C : ℝ := |(c : ℝ)| with hC
  have hA0 : 0 < A := abs_pos.mpr (by exact_mod_cast hNx0)
  have hC0 : 0 < C := abs_pos.mpr (by exact_mod_cast hc)
  have hNxR : A * C ^ h ≤ C ^ (d * h) := by
    rw [hA, hC]; exact_mod_cast hNx
  have hprod' : A⁻¹ ≤ (C ^ (d * h))⁻¹ * P ^ h := by
    convert hprod using 2
    · rw [hA]; push_cast; rfl
    · rw [hC]; push_cast; rw [abs_pow, pow_mul, inv_pow]
  have h1 : C ^ (d * h) ≤ A * P ^ h := by
    have X := mul_le_mul_of_nonneg_right hprod' (le_of_lt (mul_pos hA0 (pow_pos hC0 (d * h))))
    have e1 : A⁻¹ * (A * C ^ (d * h)) = C ^ (d * h) := by field_simp
    have e2 : (C ^ (d * h))⁻¹ * P ^ h * (A * C ^ (d * h)) = A * P ^ h := by field_simp
    rwa [e1, e2] at X
  have h2 : C ^ h ≤ P ^ h := by
    have := hNxR.trans h1
    exact le_of_mul_le_mul_left this hA0
  exact (pow_le_pow_iff_left₀ hC0.le hP0 hpos.ne').mp h2

/-- The finite half in logarithmic form (the hypothesis of `arithGeneric_of_finite`). -/
theorem log_lead_le :
    letI := hB.nf
    log (F.leadingCoeff : ℝ) ≤ ∑ᶠ v : FinitePlace ℚ⟮α⟯, log⁺ (v (AdjoinSimple.gen ℚ α)) := by
  have := hB.nf
  have hc : (F.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hB.ne_zero
  have e : ∑ᶠ v : FinitePlace ℚ⟮α⟯, log⁺ (v (AdjoinSimple.gen ℚ α)) =
      log (∏ᶠ v : FinitePlace ℚ⟮α⟯, max 1 (v (AdjoinSimple.gen ℚ α))) := by
    rw [log_finprod (fun v => lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact finsum_congr (fun v => posLog_eq_log_max_one (apply_nonneg _ _))
  rw [e, ← log_abs]
  exact log_le_log (abs_pos.mpr hc) hB.lead_le_finprod

/-- **Positive arithmetic input for every algebraic base with `M(α) > α²`** (no monicity). -/
theorem arithGeneric_of_algBase (hM : α ^ 2 < mahler F) : ArithGeneric α F :=
  hB.arithGeneric_of_finite hM hB.log_lead_le

open MeasureTheory in
/-- **End-to-end product bound for every real algebraic `α > 1` with `M(α) > α²`**:
on `|t| ∈ [π α^N, π α^{N+1})` the characteristic function of the fair Bernoulli convolution is
`≤ cos(π / ∑|F_k|)^k` with `k ≥ c (log N)²`. -/
theorem fourier_product_bound_of_algBase (hM : α ^ 2 < mahler F) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ t : ℝ, π * α ^ N₀ ≤ |t| →
      ∃ N : ℕ, N₀ ≤ N ∧ α ^ N ≤ |t| / π ∧ |t| / π < α ^ (N + 1) ∧
        ∃ k : ℕ, c * log N ^ 2 ≤ k ∧
          ‖charFun (bernoulliConv α) t‖ ≤ cos (π / coeffSum F) ^ k :=
  hB.fourier_product_bound (hB.arithGeneric_of_algBase hM)

end AlgBase

end Astra.Fourier