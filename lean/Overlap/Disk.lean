import Overlap.Converse
import Overlap.Algebraic

/-! # The rate bound on the closed disk
Adapt the algebraic norm estimates of Further/Algebraic to count
distinct values even when the words collide. -/
open Finset Filter Real Polynomial IntermediateField MeasureTheory
open scoped Classical Topology
namespace Astra.Overlap.Disk
open Information Density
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

private lemma disk_bound {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {x : K} (hx : IsIntegral ℤ x) (i : K →ₐ[ℚ] ℂ) {a : ℝ} (ha : 1 < a)
    (hi : i x = a) (hc : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ i → ‖σ x‖ ≤ 1)
    {p : ℝ} (hp : 0 < p) (hu : p < 1) : rate hp hu a⁻¹ ≤ log a := by
  let D := (univ.erase i).card
  let H := rate hp hu a⁻¹
  have ha0 : 0 < a := by linarith
  by_contra! h
  have hlt : a / exp H < 1 := (div_lt_one (exp_pos _)).mpr ((log_lt_iff_lt_exp ha0).mp h)
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one (D+1)
    (show 0 ≤ a / exp H by positivity) hlt
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  let B := (n:ℝ) * a^n * n^D
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hn' (one_le_pow₀ ha.le)) (one_le_pow₀ hn')
  have hex : 2*B < exp (n*H) := by
    rw [exp_nat_mul]
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ (n:ℝ) D] at hsmall
    unfold B
    linarith
  let word := fun (u : Fin n → Bool) (j : ℕ) => if h : j < n then u ⟨j,h⟩ else false
  let y := fun (u : Fin n → Bool) => bitPoly a n (word u) * (n:ℝ)^D
  have low (u) : 0 ≤ y u := by
    unfold y bitPoly
    exact mul_nonneg (sum_nonneg fun j _ => by split <;> positivity) (by positivity)
  have high (u) : y u ≤ B := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold bitPoly
    calc
      _ ≤ ∑ _j ∈ range n, a^n := by
        apply sum_le_sum
        intro j _
        split
        · exact pow_le_pow_right₀ ha.le (Nat.sub_le _ _)
        · positivity
      _ = _ := by simp
  let c := fun u => ⌊y u⌋₊
  have he (u) : bitPoly a n (word u) = a^n * value n a⁻¹ u := by
    rw [(bit_eval i ha hi n (word u)).2, ← Fin.sum_univ_eq_sum_range]
    simp [value, Information.digits,word]
  have hf (u v) : value n a⁻¹ u = value n a⁻¹ v ↔ c u = c v := by
    constructor
    · intro e
      simp only [c,y,he,e]
    intro eq
    have hnear : |y u - y v| < 1 := by
      have hh := Nat.lt_floor_add_one (y u)
      have hl := Nat.floor_le (low u)
      unfold c at eq
      rw [eq] at hh hl
      exact abs_lt.mpr (by constructor <;> linarith [Nat.lt_floor_add_one (y v), Nat.floor_le (low v)])
    obtain ⟨h1,_⟩ := bit_eval i ha hi n (word u)
    obtain ⟨h2,_⟩ := bit_eval i ha hi n (word v)
    by_contra ne
    have hne : bitPoly x n (word u) - bitPoly x n (word v) ≠ 0 := by
      intro h0
      have e := congrArg i (sub_eq_zero.mp h0)
      rw [h1,h2,Complex.ofReal_inj,he,he] at e
      exact ne (mul_left_cancel₀ (pow_pos ha0 n).ne' e)
    have hg := norm_gap i ((bit_int hx n _).sub (bit_int hx n _)) hne
      (fun σ hσ => bit_small σ (hc σ hσ) n _ _)
    rw [map_sub,h1,h2,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hg
    unfold y at hnear
    rw [← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^D)] at hnear
    exact hnear.not_ge hg
  have hcard := initial_entropy (positive hp hu n) (coin n p hp hu).mass_one c
    (range (⌊B⌋₊+1)) (fun u => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (high u))))
  rw [card_range,Nat.cast_succ] at hcard
  have hr := rate_le hp hu a⁻¹ n
  rw [entropy,observed_congr _ _ c hf] at hr
  have hm : n*H ≤ log ((⌊B⌋₊:ℝ)+1) := hr.trans hcard
  exact hm.not_gt ((log_lt_iff_lt_exp (by positivity)).mpr
    (by linarith [Nat.floor_le (by linarith : 0 ≤ B)]))

theorem rate_le_disk {a : ℝ} {P : ℤ[X]} (ha : 1 < a)
    (hz : (a : ℂ) ∈ P.aroots ℂ) (hm : P.Monic)
    (hc : ∀ z ∈ P.aroots ℂ, z ≠ (a:ℂ) → ‖z‖ ≤ 1)
    {p : ℝ} (hp : 0 < p) (hu : p < 1) : rate hp hu a⁻¹ ≤ log a := by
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
  refine disk_bound hxi K.val ha rfl ?_ hp hu
  intro σ hσ
  apply hc
  · refine mem_aroots.mpr ⟨hm.ne_zero, ?_⟩
    change aeval ((σ.restrictScalars ℤ) x) P = 0
    rw [aeval_algHom_apply, hx, map_zero]
  · intro he
    exact hσ ((adjoin.powerBasis hq).algHom_ext (by rw [adjoin.powerBasis_gen]; exact he))

end Astra.Overlap.Disk
#print axioms Astra.Overlap.Disk.rate_le_disk
