import Many.GapHeight

/-! # Finite two-sided entropy certificates, including exact overlaps -/
open NumberField Real IntermediateField Finset
open scoped Classical
namespace Astra.Many
open Gaps
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {lam : ℝ}

private lemma suffix_range (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ) (x : Word α n) :
    0 ≤ val A n lam x ∧ val A n lam x ≤ 1/(1-lam) := by
  have hX : 0 ≤ val A n lam x := by
    refine sum_nonneg fun i _ => ?_
    exact mul_nonneg (pow_pos h0 _).le (A.lo _)
  have hu : val A n lam x ≤ ∑ i ∈ range n, lam ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_le_sum fun i _ => ?_
    exact mul_le_of_le_one_right (pow_pos h0 _).le (A.hi _)
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h0.le h1
  rw [Nat.Ico_zero_eq_range, pow_zero] at hg
  exact ⟨hX,hu.trans hg⟩

/-- If compatible normalized differences are separated by 1/T, at most
1 + T/(1-lambda) distinct prefix values can occur over one observation. -/
theorem list_of_spacing (hl : 0 < lam) (hu : lam < 1) (m : ℕ) {T : ℝ} (ht : 0 < T)
    (gap : ∀ n (u v : Word α m) (s t : Word α n),
      (val A m lam u - val A m lam v)/lam^m = val A n lam s - val A n lam t →
      val A m lam u ≠ val A m lam v → 1 ≤ |val A n lam s - val A n lam t| * T) :
    ListBound A lam (val A m lam) (1 + 1/(1-lam) * T) := by
  intro n z
  let W := (univ : Finset (Word α m)).filter fun u =>
    ∃ v : Word α n, val A m lam u + lam^m * val A n lam v = z
  let L := W.image (val A m lam)
  let f (a : ℝ) := (z-a)/lam^m * T
  let B := 1/(1-lam) * T
  have hB : 0 ≤ B := by unfold B; have := sub_pos.mpr hu; positivity
  have showL (a : ℝ) (ha : a ∈ L) :
      ∃ (u : Word α m) (v : Word α n), val A m lam u = a ∧
        a + lam^m * val A n lam v = z ∧ f a = val A n lam v * T := by
    obtain ⟨u,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv⟩ := (mem_filter.mp hw).2
    refine ⟨u,v,rfl,hv,?_⟩
    unfold f
    rw [← hv,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_pos hl m).ne']
  have hf (a : ℝ) (ha : a ∈ L) : 0 ≤ f a ∧ f a ≤ B := by
    obtain ⟨u,v,_,_,he⟩ := showL a ha
    rw [he]
    obtain ⟨h1,h2⟩ := suffix_range A hl hu n v
    exact ⟨mul_nonneg h1 ht.le,mul_le_mul_of_nonneg_right h2 ht.le⟩
  refine ⟨L,?_,fun u v he => mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,v,he⟩,rfl⟩⟩
  have hc : L.card ≤ (range (⌊B⌋₊ + 1)).card := by
    refine card_le_card_of_injOn (fun a => ⌊f a⌋₊)
      (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hf a ha).2))) ?_
    intro a ha b hb hab
    change ⌊f a⌋₊ = ⌊f b⌋₊ at hab
    have hnear : |f b - f a| < 1 := by
      have h1 := Nat.lt_floor_add_one (f a)
      have h2 := Nat.floor_le (hf a ha).1
      rw [hab] at h1 h2
      exact abs_lt.mpr (by constructor <;> linarith [Nat.lt_floor_add_one (f b),Nat.floor_le (hf b hb).1])
    obtain ⟨u,v,rfl,ha',hfa⟩ := showL a ha
    obtain ⟨i,j,rfl,hb',hfb⟩ := showL b hb
    by_contra hne
    rw [hfb,hfa,← sub_mul,abs_mul,abs_of_pos ht] at hnear
    refine hnear.not_ge (gap n u i j v ?_ hne)
    rw [div_eq_iff (pow_pos hl m).ne']
    linarith only [ha',hb']
  rw [card_range] at hc
  have hh : (L.card:ℝ) ≤ (⌊B⌋₊:ℝ)+1 := by exact_mod_cast hc
  exact hh.trans ((add_le_add_left (Nat.floor_le hB) 1).trans_eq (add_comm _ _))

variable (L : IntermediateField ℚ ℝ) [NumberField L] (x : L) (d : α → L)
    (hd : ∀ i, (d i : ℝ) = A.d i)
include hd

omit [NumberField L] in
private lemma eval_diff (n : ℕ) (u v : Word α n) :
    (↑(diff d x n u v) : ℝ) = val A n (x:ℝ) u - val A n (x:ℝ) v := by
  change L.val (diff d x n u v) = _
  simp only [diff,map_sum,map_mul,map_pow,map_sub,val,term,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change (x:ℝ)^(i:ℕ) * ((d (u i):ℝ) - (d (v i):ℝ)) = _
  rw [hd,hd,mul_sub]

theorem approximation_field (hl : 0 < (x:ℝ)) (hu : (x:ℝ) < 1) :
    ∃ E : ℝ, ∀ m : ℕ, 0 < m →
      entropy A x m - (E + unitCount x * log m) ≤ m * rate A x ∧
      m * rate A x ≤ entropy A x m := by
  let f := Complex.ofRealHom.comp L.val.toRingHom
  have hx : x ≠ 0 := by intro he; simp [he] at hl
  obtain ⟨C,hC,hg⟩ := spacing d x hx (InfinitePlace.mk f)
  let B := 1/(1-(x:ℝ))
  have hB : 0 < B := one_div_pos.mpr (sub_pos.mpr hu)
  refine ⟨log (1+B*C),fun m hm => ⟨?_,rate_le ..⟩⟩
  let T := C * (m:ℝ)^unitCount x
  have ht : 0 < T := by unfold T; positivity
  have hlist : ListBound A (x:ℝ) (val A m x) (1+B*T) := by
    refine list_of_spacing A hl hu m ht ?_
    intro n u v s t he hne
    have hreal : (↑(scaled d x m u v) : ℝ) = (val A m x u - val A m x v)/(x:ℝ)^m := by
      change L.val (scaled d x m u v) = _
      rw [scaled,map_mul,map_pow,map_inv₀]
      change ((x:ℝ)⁻¹)^m * (↑(diff d x m u v):ℝ) = _
      rw [eval_diff A L x d hd,inv_pow,div_eq_mul_inv,mul_comm]
    have hc : scaled d x m u v = diff d x n s t := by
      apply Subtype.ext
      exact hreal.trans (he.trans (eval_diff A L x d hd n s t).symm)
    have hn : scaled d x m u v ≠ 0 := by
      intro hh
      rw [hh] at hreal
      exact div_ne_zero (sub_ne_zero.mpr hne) (pow_pos hl m).ne' hreal.symm
    have hnorm : (InfinitePlace.mk f) (scaled d x m u v) =
        |val A n x s - val A n x t| := by
      rw [InfinitePlace.apply]
      change ‖((↑(scaled d x m u v):ℝ):ℂ)‖ = _
      rw [Complex.norm_real,Real.norm_eq_abs,hreal,he]
    simpa only [hnorm] using hg m n u v s t hm hc hn
  refine le_trans (sub_le_sub_left ?_ _) (list_bound A hl hm (by positivity) hlist)
  rw [← log_pow,← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold T
  linarith only [one_le_pow₀ h1 (n := unitCount x)]

end
end Astra.Many
#print axioms Astra.Many.approximation_field
