import Distinct

/-!
# Removing the Pisot and Salem exclusions from the density criterion

For a monic base with all other conjugates in the closed unit disk,
the algebraic norm prevents two distinct sums of powers from lying
too close. Below base two, there would be too many such sums.
-/
open Finset Filter Real Polynomial IntermediateField MeasureTheory
open scoped Classical Topology
namespace Astra.Density

private lemma norm_gap {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (i : K →ₐ[ℚ] ℂ) {y : K} (hy : IsIntegral ℤ y) (ne : y ≠ 0)
    {B : ℝ} (bound : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ i → ‖σ y‖ ≤ B) :
    1 ≤ ‖i y‖ * B ^ (univ.erase i).card := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hy)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, map_zero] at hm
    exact (Algebra.norm_ne_zero_iff.mpr ne) hm.symm
  have he := Algebra.norm_eq_prod_embeddings ℚ ℂ y
  rw [← hm, eq_intCast, map_intCast, ← mul_prod_erase _ _ (mem_univ i)] at he
  have hlo : 1 ≤ ‖(m:ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hm0
  rw [he, norm_mul, norm_prod] at hlo
  refine hlo.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ hσ => bound σ (mem_erase.mp hσ).1

private noncomputable def bitPoly {K : Type} [Field K] (x : K) (n : ℕ) (u : ℕ → Bool) : K :=
  ∑ j ∈ range n, if u j then x ^ (n-j) else 0

private lemma bit_int {K : Type} [Field K] {x : K} (hx : IsIntegral ℤ x)
    (n : ℕ) (u : ℕ → Bool) : IsIntegral ℤ (bitPoly x n u) := by
  apply IsIntegral.sum
  intro j _
  split
  · exact hx.pow _
  · exact isIntegral_zero

private lemma bit_small {K : Type} [Field K] [Algebra ℚ K] {x : K}
    (σ : K →ₐ[ℚ] ℂ) (hs : ‖σ x‖ ≤ 1) (n : ℕ) (u v : ℕ → Bool) :
    ‖σ (bitPoly x n u - bitPoly x n v)‖ ≤ n := by
  rw [bitPoly, bitPoly, ← sum_sub_distrib, map_sum]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _j ∈ range n, (1:ℝ))
  · apply sum_le_sum
    intro j _
    have hp := pow_le_one₀ (norm_nonneg _) hs (n := n-j)
    cases hu : u j <;> cases hv : v j <;> simp [norm_pow,hp]
  simp

private lemma bit_eval {K : Type} [Field K] [Algebra ℚ K] {x : K}
    (i : K →ₐ[ℚ] ℂ) {a : ℝ} (ha : 1 < a) (hi : i x = a)
    (n : ℕ) (u : ℕ → Bool) :
    i (bitPoly x n u) = ((bitPoly a n u : ℝ) : ℂ) ∧
    bitPoly a n u = a^n * ∑ j ∈ range n, a⁻¹ ^ j * dig (u j) := by
  constructor
  · simp only [bitPoly, map_sum, Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    cases h : u j <;> simp [hi]
  rw [bitPoly, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have ha0 : 0 < a := by linarith
  have he : a^(n-j) = a^n / a^j := by
    rw [eq_div_iff (pow_pos ha0 j).ne', ← pow_add, Nat.sub_add_cancel (mem_range.mp hj).le]
  cases h : u j <;> simp [dig,he,inv_pow,div_eq_mul_inv]

private lemma packing {a : ℝ} (ha : 1 < a) (ha' : a < 2) (D : ℕ)
    (gap : ∀ (n : ℕ) (u v : ℕ → Bool), (∃ j < n, u j ≠ v j) →
      1 ≤ |bitPoly a n u - bitPoly a n v| * (n:ℝ)^D) : False := by
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one (D+1)
    (show 0 ≤ a/2 by linarith) (by linarith)
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  have hb : (n:ℝ)*a^n*n^D < (2:ℝ)^(n-1) := by
    have he : (2:ℝ)^n = 2^(n-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), he, pow_succ (n:ℝ) D] at hsmall
    linarith
  let word := fun (u : Fin n → Bool) (j : ℕ) => if h : j < n then u ⟨j,h⟩ else false
  let y := fun (u : Fin n → Bool) => bitPoly a n (word u) * (n:ℝ)^D
  have ha0 : 0 < a := by linarith
  have low (u) : 0 ≤ y u := by
    unfold y bitPoly
    exact mul_nonneg (sum_nonneg fun j _ => by split <;> positivity) (by positivity)
  have high (u) : y u < (2:ℝ)^(n-1) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hb
    unfold bitPoly
    calc
      _ ≤ ∑ _j ∈ range n, a^n := by
        apply sum_le_sum
        intro j _
        split
        · exact pow_le_pow_right₀ ha.le (Nat.sub_le _ _)
        · positivity
      _ = _ := by simp
  let idx : (Fin n → Bool) → Fin (2^(n-1)) := fun u =>
    ⟨⌊y u⌋₊, (Nat.floor_lt (low u)).mpr (by exact_mod_cast high u)⟩
  obtain ⟨u,v,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (by omega))
  have hf : ⌊y u⌋₊ = ⌊y v⌋₊ := congrArg Fin.val h
  have hnear : |y u - y v| < 1 := by
    have hu := Nat.lt_floor_add_one (y u)
    have hl := Nat.floor_le (low u)
    rw [hf] at hu hl
    exact abs_lt.mpr (by constructor <;> linarith [Nat.lt_floor_add_one (y v), Nat.floor_le (low v)])
  have diff : ∃ j < n, word u j ≠ word v j := by
    by_contra! h
    exact ne (funext fun j => by simpa [word,j.isLt] using h j.val j.isLt)
  unfold y at hnear
  rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^D)] at hnear
  exact hnear.not_ge (gap n _ _ diff)

private lemma disk_collision {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x : K} (hx : IsIntegral ℤ x) (i : K →ₐ[ℚ] ℂ) {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (hi : i x = a) (hc : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ i → ‖σ x‖ ≤ 1) :
    ¬ NoOverlap a⁻¹ := by
  intro hd
  apply packing ha ha' (univ.erase i).card
  intro n u v diff
  obtain ⟨hu,eu⟩ := bit_eval i ha hi n u
  obtain ⟨hv,ev⟩ := bit_eval i ha hi n v
  have hne : bitPoly x n u - bitPoly x n v ≠ 0 := by
    intro h
    have he := congrArg i (sub_eq_zero.mp h)
    rw [hu,hv,Complex.ofReal_inj,eu,ev] at he
    exact hd n u v diff (mul_left_cancel₀ (pow_ne_zero _ (by linarith : a ≠ 0)) he)
  have h := norm_gap i ((bit_int hx n u).sub (bit_int hx n v)) hne
    (fun σ hσ => bit_small σ (hc σ hσ) n u v)
  rw [map_sub,hu,hv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem collision_of_closed_disk {a : ℝ} {P : ℤ[X]} (ha : 1 < a) (ha' : a < 2)
    (hz : (a : ℂ) ∈ P.aroots ℂ) (hm : P.Monic)
    (hc : ∀ z ∈ P.aroots ℂ, z ≠ (a:ℂ) → ‖z‖ ≤ 1) : ¬ NoOverlap a⁻¹ := by
  have hint : IsIntegral ℤ (a : ℂ) := ⟨P, hm, (mem_aroots.mp hz).2⟩
  have hq : IsIntegral ℚ (a : ℂ) := hint.tower_top
  let K := ℚ⟮(a : ℂ)⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hq
  let x : K := AdjoinSimple.gen ℚ (a : ℂ)
  have hx : aeval x P = 0 := by
    apply (K.val.restrictScalars ℤ).injective
    change (K.val.restrictScalars ℤ) (aeval x P) = (K.val.restrictScalars ℤ) 0
    rw [map_zero, ← aeval_algHom_apply (K.val.restrictScalars ℤ) x P]
    exact (mem_aroots.mp hz).2
  have hxi : IsIntegral ℤ x := ⟨P, hm, hx⟩
  refine disk_collision hxi K.val ha ha' rfl ?_
  intro σ hσ
  apply hc
  · refine mem_aroots.mpr ⟨hm.ne_zero, ?_⟩
    change aeval ((σ.restrictScalars ℤ) x) P = 0
    rw [aeval_algHom_apply, hx, map_zero]
  · intro he
    exact hσ ((adjoin.powerBasis hq).algHom_ext (by rw [adjoin.powerBasis_gen]; exact he))

end Astra.Density

namespace Astra
open Density

/-- With distinct finite binary sums the entropy criterion needs no further
arithmetic restriction on an algebraic reciprocal in (1,2). -/
theorem no_overlap_density_iff {a : ℝ} (ha : 1 < a) (ha' : a < 2)
    (halg : IsAlgebraic ℚ a) (hd : NoOverlap a⁻¹)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    bernoulliConv a⁻¹ p ≪ volume ↔ log a < binEntropy p := by
  apply distinct_density_iff ha ha' halg _ _ hd hp hp'
  · rintro ⟨_,P,_,hz,hm,hc⟩
    exact collision_of_closed_disk ha ha' hz hm (fun z h ne => (hc z h ne).le) hd
  · rintro ⟨_,P,_,hz,hm,hc,_⟩
    exact collision_of_closed_disk ha ha' hz hm hc hd

end Astra
#print axioms Astra.Density.collision_of_closed_disk
#print axioms Astra.no_overlap_density_iff
