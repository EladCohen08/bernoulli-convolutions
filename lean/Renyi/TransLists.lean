import Renyi.TransCode
import Renyi.Pressure

/-! # Bounded prefix ambiguity for transcendental ratios -/
open IntermediateField Finset Real Filter Topology
open scoped Classical
namespace Astra.Renyi
open Many
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {l : ℝ}

def lastLetters {m : ℕ} (k : ℕ) (u : Word α m) (i : Fin k) :=
  if h : i.val < m then u ⟨m-1-i.val,by omega⟩ else A.left

lemma last_agree {m k : ℕ} {u v : Word α m}
    (he : lastLetters A k u = lastLetters A k v) (j : Fin m) (hj : m ≤ j.val+k) :
    u j = v j := by
  let i : Fin k := ⟨m-1-j.val,by omega⟩
  have hi : i.val < m := by unfold i; simp only; omega
  have hh := congrFun he i
  simp only [lastLetters,dite_eq_left hi] at hh
  have hx : (⟨m-1-i.val,by omega⟩ : Fin m) = j := by
    apply Fin.ext
    change m-1-(m-1-j.val) = _
    omega
  rwa [hx] at hh

theorem transcendental_boundary (ht : Transcendental ℚ l) :
    ∃ k : ℕ, ∀ (m n : ℕ) (u v : Word α m) (s t : Word α n), 0 < m →
      val A m l u + l^m*val A n l s = val A m l v + l^m*val A n l t →
      lastLetters A k u = lastLetters A k v → val A m l u = val A m l v := by
  let x : ℚ⟮l⟯ := ⟨l,mem_adjoin_simple_self ℚ l⟩
  obtain ⟨P,hP⟩ := coordinates A ℚ⟮l⟯
  choose K hK using fun i => TransCode.boundary A x (P i) rfl ht
  obtain ⟨k,hk⟩ := (Set.finite_range K).bddAbove
  refine ⟨k,fun m n u v s t hm he h =>
    hP _ (val_mem A _ x _ u) _ (val_mem A _ x _ v) (fun i =>
      hK i m n u v s t hm he (fun j hj => last_agree A h j ?_))⟩
  have hi : K i ≤ k := hk ⟨i,rfl⟩
  omega

/-- No independence assumption on the digit positions over the contraction field. -/
theorem transcendental_lists (ht : Transcendental ℚ l) :
    ∃ C : ℝ, 0 < C ∧ UniformLists A l C := by
  obtain ⟨k,hk⟩ := transcendental_boundary A ht
  have : Nonempty α := ⟨A.left⟩
  refine ⟨Fintype.card (Fin k → α),by exact_mod_cast Fintype.card_pos,fun m hm n z => ?_⟩
  let W := (univ : Finset (Word α m)).filter fun w =>
    ∃ v : Word α n, val A m l w + l^m * val A n l v = z
  let S := W.image (val A m l)
  have rep (a : S) : ∃ u : Word α m, ∃ v : Word α n,
      val A m l u = a ∧ a.val + l^m * val A n l v = z := by
    obtain ⟨u,hw,hu⟩ := mem_image.mp a.property
    obtain ⟨v,hv⟩ := (mem_filter.mp hw).2
    exact ⟨u,v,hu,by rwa [← hu]⟩
  choose u v he hh using rep
  have hi : Function.Injective (fun a => lastLetters A k (u a)) := by
    intro a b hab
    have h1 := hh a
    have h2 := hh b
    rw [← he] at h1 h2
    exact Subtype.ext ((he a).symm.trans ((hk m n (u a) (u b) (v a) (v b)
      hm (h1.trans h2.symm) hab).trans (he b)))
  have hb := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe] at hb
  exact ⟨S,by exact_mod_cast hb, fun u v h =>
    mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,v,h⟩,rfl⟩⟩

/-- Every real contraction has polynomially bounded prefix ambiguity. -/
theorem all_lists (hl : 0 < l) (hu : l < 1) :
    ∃ (C : ℝ) (s : ℕ), 0 < C ∧ PolyLists A l C s := by
  by_cases ha : IsAlgebraic ℚ l
  · exact real_lists A hl hu ha
  obtain ⟨C,hC,hk⟩ := transcendental_lists A ha
  exact ⟨C,0,hC,by simpa only [Nat.cast_zero] using uniform_poly A l hk⟩

theorem all_bounds (hl : 0 < l) (hu : l < 1) :
    ∃ (E : ℝ) (s : ℕ), ∀ m : ℕ, 0 < m →
      (entropy A l m - (E + s * log m) ≤ m * rate A l ∧
        m * rate A l ≤ entropy A l m) ∧
      ∀ q : ℝ, 1 < q → H A l q m - (E + s * log m) ≤ m * h A l q ∧
        m * h A l q ≤ H A l q m := by
  obtain ⟨C,s,hC,hk⟩ := all_lists A hl hu
  exact ⟨log C,s,fun _ hm => ⟨shannon_bounds A hl hC hk hm,
    fun _ hq => poly_bounds A hl hq hC hk hm⟩⟩

theorem right_limit (hl : 0 < l) (hu : l < 1) :
    Tendsto (h A l) (𝓝[>] 1) (𝓝 (rate A l)) := by
  obtain ⟨C,_,hC,hk⟩ := all_lists A hl hu
  exact h_to_Shannon A l hl (poly_cheap A hC hk)

end
end Astra.Renyi
#print axioms Astra.Renyi.transcendental_boundary
#print axioms Astra.Renyi.all_bounds
#print axioms Astra.Renyi.right_limit
