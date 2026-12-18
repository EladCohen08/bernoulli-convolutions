import Renyi.Coordinates
import Renyi.Grid

/-! # Polynomial prefix lists for arbitrary real digits

Write d for the dimension of the digit span over the contraction field,
and s for the number of embeddings of that field sending the contraction
to the unit circle. The number of compatible exact prefixes is O(n^(ds)).
-/
open Real NumberField Module IntermediateField Finset
open scoped Classical
namespace Astra.Renyi
open Many Many.Gaps
noncomputable section
variable {α : Type} [Fintype α] (A : Alphabet α) (L : IntermediateField ℚ ℝ)
    [NumberField L] (x : L)

theorem real_lists_field (hl : 0 < (x:ℝ)) (hu : (x:ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ PolyLists A x C (↑(unitCount x * digitRank A L):ℝ) := by
  obtain ⟨P,hP⟩ := coordinates A L
  choose B hB hb using fun i => coord_bound A L x (P i) hl hu
  choose T hT ht using fun i => coord_gap A L x (P i) hl
  let D (i) := 1 + 2 * B i * T i
  have hd (i) : 0 < D i := by unfold D; have := hB i; have := hT i; positivity
  refine ⟨∏ i, D i, prod_pos (fun i _ => hd i),fun m hm n z => ?_⟩
  let W := (univ : Finset (Word α m)).filter fun w =>
    ∃ v : Word α n, val A m x w + (x:ℝ)^m * val A n x v = z
  let S := W.image (val A m x)
  have rep (a) (ha : a ∈ S) : ∃ u : Word α m, ∃ v : Word α n,
      val A m x u = a ∧ a + (x:ℝ)^m * val A n x v = z := by
    obtain ⟨u,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv⟩ := (mem_filter.mp hw).2
    exact ⟨u,v,rfl,hv⟩
  refine ⟨S,?_,fun u v he => mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,v,he⟩,rfl⟩⟩
  let f (a : ℝ) (i) := (P i ((z-a)/(x:ℝ)^m):ℝ)
  have get (a) (v : Word α n) (he : a + (x:ℝ)^m * val A n x v = z) (i) :
      f a i = (P i (val A n x v):ℝ) := by
    unfold f
    rw [← he,add_sub_cancel_left,mul_div_cancel_left₀ _ (pow_pos hl m).ne']
  have bound (a) (ha : a ∈ S) (i) : |f a i| ≤ B i := by
    obtain ⟨_,v,_,he⟩ := rep a ha
    rw [get a v he i]
    exact hb i n v
  let R := (m:ℝ)^unitCount x
  have hr : 1 ≤ R := one_le_pow₀ (by exact_mod_cast hm : (1:ℝ) ≤ m)
  have gap (a) (ha : a ∈ S) (b) (hb' : b ∈ S) (hne : a ≠ b) :
      ∃ i, 1 ≤ |f a i - f b i| * (T i * R) := by
    obtain ⟨u,t,rfl,he⟩ := rep a ha
    obtain ⟨v,s,rfl,he'⟩ := rep b hb'
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hne
      (hP _ (val_mem A L x _ u) _ (val_mem A L x _ v) h))
    refine ⟨i,?_⟩
    rw [get _ t he,get _ s he',abs_sub_comm]
    exact ht i m n u v s t hm (he.trans he'.symm) hi
  refine le_trans (grid S f B (fun i => T i * R)
    (fun i => mul_nonneg (hT i).le (by linarith)) bound gap hB) ?_
  calc
    _ ≤ ∏ i, (D i * R) := by
      refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · have := hB i
        have := hT i
        have : 0 < R := by linarith
        positivity
      · unfold D
        linarith only [hr]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,rpow_natCast,pow_mul]

variable {l : ℝ}

/-- The exponent is the rank of the real digits over ℚ(l) times the number
of unit-modulus conjugates of l. -/
theorem real_lists (hl : 0 < l) (hu : l < 1) (ha : IsAlgebraic ℚ l) :
    ∃ (C : ℝ) (s : ℕ), 0 < C ∧ PolyLists A l C s := by
  let K := ℚ⟮l⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional ha.isIntegral
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let y : K := ⟨l,mem_adjoin_simple_self ℚ l⟩
  obtain ⟨C,hC,hlist⟩ := real_lists_field A K y hl hu
  exact ⟨C,unitCount y * digitRank A K,hC,hlist⟩

end
end Astra.Renyi
#print axioms Astra.Renyi.real_lists
