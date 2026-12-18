import Renyi.SqSieve

/-! # Watching a delayed sum

At time j we know the true values through j-d and a coarse cell for
every remaining index through j. The geometric weights ensure that the
unseen parts, all together, can displace the target by only a fixed
fraction of a single test interval.
-/
open Real Finset Function
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} {B : ℝ} {X : Ω → ℝ} {J : Finset ℕ} {d i j T : ℕ}

def held (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (d j i : ℕ) (x : Ω) :=
  if j < i then 0 else if j < i+d then approx B X J d x else X x

def balance (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (d : ℕ) (z : ℝ) (j : ℕ)
    (x : Fin T → Ω) :=
  B^j * ((∑ i : Fin T, B⁻¹^i.val * held B X J d j i.val (x i)) - z)

def check (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (d : ℕ) (z : ℝ) (j : ℕ)
    (x : Fin T → Ω) := flag (B*|balance B X J d z j x| ≤ 1/16)

lemma check_nn (B : ℝ) (X : Ω → ℝ) (J : Finset ℕ) (d : ℕ) (z : ℝ)
    (j : ℕ) (x : Fin T → Ω) : 0 ≤ check B X J d z j x := flag_nonneg _

lemma geometric_after (hb : 64 ≤ B) (T j d : ℕ) :
    B^(j+1) * ∑ i : Fin T, (if j < i.val+d then B⁻¹^(i.val+d) else 0) ≤ 2 := by
  have hp : 0 < B := by linarith
  have hq : 0 < B⁻¹ := by positivity
  have h1 : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let I := univ.filter fun i : Fin T => j < i.val+d
  let f := fun i : Fin T => i.val+d-(j+1)
  rw [← sum_filter,mul_sum]
  have he (i : Fin T) (hi : i ∈ I) : B^(j+1)*B⁻¹^(i.val+d) = B⁻¹^(f i) := by
    have hu : j+1 ≤ i.val+d := (mem_filter.mp hi).2
    have hx : i.val+d = (j+1) + f i := by unfold f; omega
    rw [hx,pow_add B⁻¹ (j+1) (f i),← mul_assoc,inv_pow,mul_inv_cancel₀ (by positivity),one_mul]
  have hinj : Set.InjOn f ↑I := by
    intro i hi k hk h
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hk).2
    unfold f at h
    apply Fin.ext; omega
  change (∑ i ∈ I, _) ≤ _
  rw [sum_congr rfl he,← sum_image hinj]
  have hsub : I.image f ⊆ range (T+d) := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [mem_range]
    unfold f
    omega
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := T+d) hq.le h1
  rw [Nat.Ico_zero_eq_range,pow_zero] at h
  refine h.trans ?_
  have hd := sub_pos.mpr h1
  have hs : B⁻¹ ≤ 1/2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  rw [div_le_iff₀ hd]
  linarith

lemma held_error (hJ : Delays B X J) (hb : 64 ≤ B) (hx : ∀ x, |X x| ≤ 1/512)
    (d j i : ℕ) (x : Ω) :
    |B⁻¹^i * held B X J d j i x - B⁻¹^i * X x| ≤
    (if j < i+0 then B⁻¹^(i+0) else 0) * (1/512) +
    (if j < i+d then B⁻¹^(i+d) else 0) * (1/128) := by
  have h : 1 < B := by linarith
  have h0 : 0 < B := by linarith
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < B⁻¹^i),Nat.add_zero]
  unfold held
  by_cases hi : j < i
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left (by omega : j < i+d),zero_sub,abs_neg]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hx x) (by positivity)) (by positivity)
  rw [ite_eq_right hi,ite_eq_right hi,zero_mul,zero_add]
  by_cases hj : j < i+d
  · rw [ite_eq_left hj,ite_eq_left hj,pow_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [inv_pow,← div_eq_inv_mul,le_div_iff₀' (by positivity)]
    exact approx_error hJ h hx d x
  simp [hj]

lemma balance_close (hJ : Delays B X J) (hb : 64 ≤ B) (hx : ∀ x, |X x| ≤ 1/512)
    (d : ℕ) (z : ℝ) (hj : j < T) (x : Fin T → Ω)
    (he : B^T * |series B X T x-z| ≤ 1/256) :
    B * |balance B X J d z j x| ≤ 1/16 := by
  have h0 : 0 < B := by linarith
  let Y := ∑ i : Fin T, B⁻¹^i.val * held B X J d j i.val (x i)
  have hu : B^(j+1) * |Y - series B X T x| ≤ 2*(1/512)+2*(1/128) := by
    unfold Y series
    rw [← sum_sub_distrib]
    have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
      (fun i _ => held_error hJ hb hx d j i.val (x i)))
    rw [sum_add_distrib,← sum_mul,← sum_mul] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B^(j+1))).trans ?_
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (geometric_after hb T j 0) (by norm_num))
      (mul_le_mul_of_nonneg_right (geometric_after hb T j d) (by norm_num))
  have hv := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by linarith : 1 ≤ B) (show j+1 ≤ T from hj)) (abs_nonneg _)).trans he
  rw [balance,abs_mul,abs_of_pos (pow_pos h0 _),← mul_assoc,← pow_succ']
  change B^(j+1)*|Y-z| ≤ _
  apply (mul_le_mul_of_nonneg_left (abs_sub_le Y (series B X T x) z)
    (by positivity : 0 ≤ B^(j+1))).trans
  linarith only [hu,hv]

end
end Astra.Square.Delay
