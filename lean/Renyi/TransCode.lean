import Renyi.Arithmetic

/-! # The finite carry argument over a rational function field -/
open IntermediateField Polynomial Finset
open scoped Classical
namespace Astra.Renyi.TransCode
open Many
noncomputable section

variable {α : Type} [Fintype α] {l : ℝ}

lemma rational_digit (z : ℚ⟮l⟯) :
    ∃ a b : ℚ[X], aeval l b ≠ 0 ∧ aeval l a = (z:ℝ) * aeval l b := by
  obtain ⟨a,b,h⟩ := (mem_adjoin_simple_iff ℚ (z:ℝ)).mp z.property
  by_cases hb : aeval l b = 0
  · simp only [hb,div_zero] at h
    exact ⟨0,1,by simp,by simp [h]⟩
  exact ⟨a,b,hb,((eq_div_iff hb).mp h).symm⟩

lemma clear_digits (d : α → ℚ⟮l⟯) :
    ∃ (f : α → ℚ[X]) (D : ℝ), D ≠ 0 ∧ ∀ i, aeval l (f i) = (d i:ℝ)*D := by
  choose a b hb he using fun i => rational_digit (d i)
  refine ⟨fun i => a i * ∏ j ∈ univ.erase i, b j,∏ i, aeval l (b i),
    prod_ne_zero_iff.mpr (fun i _ => hb i),fun i => ?_⟩
  rw [map_mul,map_prod,he,mul_assoc,mul_prod_erase _ (fun j => aeval l (b j)) (mem_univ i)]

def code (f : α → ℚ[X]) {m : ℕ} (u : Word α m) :=
  ∑ j : Fin m, X^j.val * f (u j)

omit [Fintype α] in
lemma low_degree {f : α → ℚ[X]} {k : ℕ} (hk : ∀ i, (f i).natDegree ≤ k)
    {m : ℕ} (hm : 0 < m) {u v : Word α m}
    (hs : ∀ j : Fin m, m ≤ j.val+k → u j = v j) :
    (code f u - code f v).natDegree < m := by
  rw [code,code,← sum_sub_distrib]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m-1) ?_) (by omega)
  intro j _
  by_cases hj : m ≤ j.val+k
  · simp [hs j hj]
  rw [← mul_sub]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  have h := (natDegree_sub_le (f (u j)) (f (v j))).trans
    (max_le (hk _) (hk _))
  omega

variable (A : Alphabet α) (x : ℚ⟮l⟯) (p : ℝ →ₗ[ℚ⟮l⟯] ℚ⟮l⟯)

lemma eval_code (hx : (x:ℝ) = l) {f : α → ℚ[X]} {D : ℝ}
    (he : ∀ i, aeval l (f i) = (p (A.d i):ℝ)*D) {m : ℕ} (u : Word α m) :
    aeval l (code f u) = (p (val A m l u):ℝ)*D := by
  have h := congrArg (fun z : ℚ⟮l⟯ => (z : ℝ)) (coord_val A _ x p m u)
  change ((p (val A m x u)):ℝ) = ℚ⟮l⟯.val _ at h
  simp only [map_sum,map_mul,map_pow] at h
  rw [hx] at h
  rw [h,code,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,aeval_X,he,mul_assoc,show ℚ⟮l⟯.val x = l from hx]
  rfl

lemma boundary (hx : (x:ℝ) = l) (ht : Transcendental ℚ l) :
    ∃ k : ℕ, ∀ (m n : ℕ) (u v : Word α m) (s t : Word α n), 0 < m →
      val A m l u + l^m*val A n l s = val A m l v + l^m*val A n l t →
      (∀ j : Fin m, m ≤ j.val+k → u j = v j) → p (val A m l u) = p (val A m l v) := by
  obtain ⟨f,D,hD,hf⟩ := clear_digits (p ∘ A.d)
  obtain ⟨k,hk⟩ := (Set.finite_range (fun i => (f i).natDegree)).bddAbove
  refine ⟨k,fun m n u v s t hm he hs => ?_⟩
  have h := congrArg p he
  have hsx (y : ℝ) : p (l^m*y) = x^m * p y := by
    have h1 := coord_smul ℚ⟮l⟯ x p m y
    rwa [hx] at h1
  rw [map_add,map_add,hsx,hsx] at h
  have h' := congrArg ℚ⟮l⟯.val h
  simp only [map_add,map_mul,map_pow] at h'
  rw [show ℚ⟮l⟯.val x = l from hx] at h'
  have hv := @eval_code α _ l A x p hx f D hf
  have hp : code f u - code f v = X^m * (code f t - code f s) := by
    apply transcendental_iff_injective.mp ht
    rw [map_sub,map_mul,map_pow,aeval_X,map_sub,hv,hv,hv,hv]
    change (ℚ⟮l⟯.val (p (val A m l u)))*D - (ℚ⟮l⟯.val (p (val A m l v)))*D =
      l^m * ((ℚ⟮l⟯.val (p (val A n l t)))*D - (ℚ⟮l⟯.val (p (val A n l s)))*D)
    linear_combination D*h'
  have hz : code f u - code f v = 0 := by
    by_contra hn
    have hd := natDegree_le_of_dvd (show X^m ∣ code f u - code f v from ⟨_,hp⟩) hn
    rw [natDegree_X_pow] at hd
    exact (low_degree (fun i => hk ⟨i,rfl⟩) hm hs).not_ge hd
  have hh := congrArg (aeval l) (sub_eq_zero.mp hz)
  rw [hv,hv,mul_left_inj' hD] at hh
  exact Subtype.ext hh

end
end Astra.Renyi.TransCode
