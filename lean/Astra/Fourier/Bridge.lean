import Astra.Fourier.Section8

/-!
# Bridge: from `AlgBase α F` to a `RealSetup` on `K = ℚ⟮α⟯`

* `F` irreducible with a real root `α > 1` is primitive, `F(0) ≠ 0`, and `F'(α) ≠ 0`;
* `K = ℚ⟮α⟯ ⊆ ℝ` is a number field, `a = α ∈ K`, `w₀` the place of the inclusion
  `K ⊆ ℝ ⊆ ℂ` (real, so `mult = 1`); it is the only infinite place sending `a` to `α`;
* the infinite part of `h(a)` is `∑_{F(z) = 0} log⁺ |z| = log M(F) - log |lead F|`.
-/

noncomputable section

open Polynomial NumberField Real IntermediateField

set_option linter.unusedSectionVars false

namespace Astra.Fourier

namespace AlgBase

variable {α : ℝ} {F : ℤ[X]} (hB : AlgBase α F)
include hB

lemma ne_zero : F ≠ 0 := hB.irred.ne_zero

lemma α_pos : 0 < α := by linarith [hB.one_lt]

lemma isPrimitive : F.IsPrimitive := by
  intro r ⟨g, hg⟩
  rcases hB.irred.isUnit_or_isUnit hg with h | h
  · exact Polynomial.isUnit_C.mp h
  · exfalso
    obtain ⟨u, hu1, hu⟩ := Polynomial.isUnit_iff.mp h
    have hroot := hB.root
    rw [hg, ← hu, ← C_mul, aeval_C] at hroot
    have hF := hB.ne_zero
    rw [hg, ← hu, ← C_mul] at hF
    have : (r * u : ℤ) ≠ 0 := fun h0 => hF (by rw [h0, C_0])
    rw [eq_intCast] at hroot
    exact this (by exact_mod_cast hroot)

lemma coeff_zero_ne : F.coeff 0 ≠ 0 := by
  intro h0
  have hX : X ∣ F := X_dvd_iff.mpr h0
  obtain ⟨g, hg⟩ := hX
  rcases hB.irred.isUnit_or_isUnit hg with h | h
  · exact not_isUnit_X h
  · obtain ⟨u, hu1, hu⟩ := Polynomial.isUnit_iff.mp h
    have hroot := hB.root
    rw [hg, ← hu, aeval_mul, aeval_X, aeval_C] at hroot
    have hu0 : (algebraMap ℤ ℝ u) ≠ 0 := by
      rw [eq_intCast]; exact_mod_cast hu1.ne_zero
    rcases mul_eq_zero.mp hroot with h1 | h1
    · linarith [hB.α_pos]
    · exact hu0 h1

lemma irreducible_map : Irreducible (F.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hB.isPrimitive).mp hB.irred

lemma separable_map : (F.map (Int.castRingHom ℚ)).Separable :=
  PerfectField.separable_of_irreducible hB.irreducible_map

lemma aeval_complex : aeval (α : ℂ) F = 0 := aeval_real_complex hB.root

lemma derivative_ne : aeval (α : ℂ) (derivative F) ≠ 0 := by
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  have h0 : (F.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ ℂ) (α : ℂ) = 0 := by
    rw [eval₂_map, hcomp, ← aeval_def]; exact hB.aeval_complex
  have h := hB.separable_map.eval₂_derivative_ne_zero (algebraMap ℚ ℂ) h0
  rwa [derivative_map, eval₂_map, hcomp, ← aeval_def] at h

lemma isIntegral : IsIntegral ℚ α := by
  have h : IsAlgebraic ℚ α := ⟨F.map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).mpr hB.ne_zero,
    by rw [aeval_map_algebraMap]; exact hB.root⟩
  exact h.isIntegral

/-! ### The number field `ℚ⟮α⟯` -/

/-- `ℚ⟮α⟯` is a number field. -/
theorem nf : NumberField ℚ⟮α⟯ :=
  haveI := adjoin.finiteDimensional hB.isIntegral
  ⟨⟩

/-- The real embedding `ℚ⟮α⟯ ⊆ ℝ ⊆ ℂ`. -/
def φ0 (α : ℝ) : ℚ⟮α⟯ →+* ℂ := Complex.ofRealHom.comp (algebraMap ℚ⟮α⟯ ℝ)

omit hB in
lemma φ0_gen : φ0 α (AdjoinSimple.gen ℚ α) = (α : ℂ) := by
  simp [φ0]

omit hB in
lemma φ0_isReal : ComplexEmbedding.IsReal (φ0 α) := by
  rw [ComplexEmbedding.isReal_iff]
  ext x
  simp [φ0, ComplexEmbedding.conjugate_coe_eq]

/-- Ring homs out of `ℚ⟮α⟯` are determined by the image of `α`. -/
lemma ringHom_ext {f g : ℚ⟮α⟯ →+* ℂ}
    (h : f (AdjoinSimple.gen ℚ α) = g (AdjoinSimple.gen ℚ α)) : f = g := by
  apply (RingHom.equivRatAlgHom ℚ⟮α⟯ ℂ).injective
  apply (adjoin.powerBasis hB.isIntegral).algHom_ext
  simpa [RingHom.equivRatAlgHom_apply] using h

lemma aeval_gen : aeval (AdjoinSimple.gen ℚ α) F = 0 := by
  apply (algebraMap ℚ⟮α⟯ ℝ).injective
  rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  exact hB.root

/-- The setup on `ℚ⟮α⟯`. -/
def setup : @RealSetup ℚ⟮α⟯ _ hB.nf :=
  letI := hB.nf
  { a := AdjoinSimple.gen ℚ α
    F := F
    α := α
    w0 := InfinitePlace.mk (φ0 α)
    hmult := (show InfinitePlace.IsReal (InfinitePlace.mk (φ0 α)) from
      ⟨_, φ0_isReal, rfl⟩).mult_eq_one
    hc0 := hB.coeff_zero_ne
    hFa := hB.aeval_gen
    hFα := hB.root
    hα1 := hB.one_lt
    hα := by rw [InfinitePlace.embedding_mk_eq_of_isReal φ0_isReal, φ0_gen]
    hgen := fun w hw => by
      have : w.embedding = φ0 α := hB.ringHom_ext (by rw [hw, φ0_gen])
      rw [← InfinitePlace.mk_embedding w, this]
    hF' := hB.derivative_ne }

end AlgBase

/-! ### Heights: infinite places ↔ complex roots -/

lemma sum_mult_eq_sum_emb {K : Type*} [Field K] [NumberField K] (f : ℝ → ℝ) (x : K) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * f (w x) = ∑ φ : K →+* ℂ, f ‖φ x‖ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => f ‖φ x‖)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)), f ‖φ x‖ = f (w x) := by
    intro φ hφ; rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
  rw [Finset.sum_congr rfl this, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

namespace AlgBase

variable {α : ℝ} {F : ℤ[X]} (hB : AlgBase α F)
include hB

lemma map_complex_ne : F.map (Int.castRingHom ℂ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hB.ne_zero

lemma map_complex_eq :
    F.map (Int.castRingHom ℂ) =
      Polynomial.C (F.leadingCoeff : ℂ) * (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
  have hirr := hB.irreducible_map
  have hroot : aeval α (F.map (Int.castRingHom ℚ)) = 0 := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]; exact hB.root
  have h := minpoly.eq_of_irreducible hirr hroot
  have hlc : (F.map (Int.castRingHom ℚ)).leadingCoeff = (F.leadingCoeff : ℚ) := by
    rw [leadingCoeff_map_of_injective (Int.castRingHom ℚ).injective_int]; rfl
  have hc : (F.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hB.ne_zero
  have h2 : F.map (Int.castRingHom ℚ) = Polynomial.C (F.leadingCoeff : ℚ) * minpoly ℚ α := by
    rw [← h, hlc, mul_comm, mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one]
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [← hcomp, ← Polynomial.map_map, h2, Polynomial.map_mul, map_C]
  congr 2

lemma roots_eq : (F.map (Int.castRingHom ℂ)).roots = (minpoly ℚ α).aroots ℂ := by
  rw [hB.map_complex_eq, roots_C_mul _ (by
    exact_mod_cast leadingCoeff_ne_zero.mpr hB.ne_zero)]

lemma roots_nodup : (F.map (Int.castRingHom ℂ)).roots.Nodup := by
  rw [hB.roots_eq]
  refine nodup_roots (Separable.map ?_)
  exact minpoly.irreducible hB.isIntegral |>.separable

lemma sum_emb_eq_roots (f : ℝ → ℝ) :
    letI := hB.nf
    ∑ φ : ℚ⟮α⟯ →+* ℂ, f ‖φ (AdjoinSimple.gen ℚ α)‖ =
      ((F.map (Int.castRingHom ℂ)).roots.map (fun z => f ‖z‖)).sum := by
  have := hB.nf
  classical
  have hnd := hB.roots_nodup
  rw [show ((F.map (Int.castRingHom ℂ)).roots.map (fun z => f ‖z‖)).sum =
      ∑ z ∈ (F.map (Int.castRingHom ℂ)).roots.toFinset, f ‖z‖ by
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnd.dedup]]
  refine Finset.sum_bij (fun φ _ => φ (AdjoinSimple.gen ℚ α)) ?_ ?_ ?_ (fun _ _ => rfl)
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

/-- The infinite part of the height of `α` in `ℚ⟮α⟯`. -/
lemma inf_height :
    letI := hB.nf
    ∑ w : InfinitePlace ℚ⟮α⟯, (w.mult : ℝ) * log⁺ (w (AdjoinSimple.gen ℚ α)) =
      log (mahler F) - log (F.leadingCoeff : ℝ) := by
  have := hB.nf
  rw [sum_mult_eq_sum_emb, hB.sum_emb_eq_roots, mahler, ← logMahlerMeasure_eq_log_MahlerMeasure,
    logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int, eq_intCast,
    Complex.norm_intCast, abs_of_pos (by exact_mod_cast hB.lead_pos)]
  ring

/-- **Equation (1)** (`η = 0`, `R = 1`) for `M(F) > α²`, given the finite-place half of the
height–Mahler identity (`∑_{v ∤ ∞} log⁺ |α|_v ≥ log lead F`; equality is classical). -/
theorem arithGeneric_of_finite (hM : α ^ 2 < mahler F)
    (hfin : letI := hB.nf
      log (F.leadingCoeff : ℝ) ≤ ∑ᶠ v : FinitePlace ℚ⟮α⟯, log⁺ (v (AdjoinSimple.gen ℚ α))) :
    ArithGeneric α F := by
  have := hB.nf
  have hlog : 2 * log α < logM (hB.setup).a := by
    show 2 * log α < Height.logHeight₁ (AdjoinSimple.gen ℚ α)
    rw [NumberField.logHeight₁_eq, hB.inf_height]
    have h2 : 2 * log α < log (mahler F) := by
      have := log_lt_log (pow_pos hB.α_pos 2) hM
      rw [log_pow] at this; push_cast at this; exact this
    linarith
  exact (hB.setup).arithGeneric hlog

/-- **Equation (1)** for algebraic integers `α` (monic `F`) with `M(F) > α²`: unconditional. -/
theorem arithGeneric_of_monic (hM : α ^ 2 < mahler F) (hmon : F.leadingCoeff = 1) :
    ArithGeneric α F := by
  refine hB.arithGeneric_of_finite hM ?_
  have := hB.nf
  rw [hmon, Int.cast_one, log_one]
  exact finsum_nonneg (fun _ => posLog_nonneg)

end AlgBase

end Astra.Fourier
