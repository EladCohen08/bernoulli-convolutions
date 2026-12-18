import Renyi.FCut
import Renyi.ONow

/-! # Energy of the subword admitted by a sparse mask -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet Word)
noncomputable section
variable {Ω : Type} [Fintype Ω] {q B : ℝ}

lemma thin_budget (hq : 1 < q) (P : Law Ω) (X : Ω → ℝ) (b : ℝ) (E : Ω → Prop)
    (hb : 0 ≤ B)
    (h : ∀ i : ℤ, (((univ.filter (fun x => E x ∧ ⌊b*X x⌋ = i)).image X).card:ℝ) ≤ B) :
    Budget q (batch P (fun x => ⌊b*X x⌋) (fun x => flag (E x))) (B^(q-1)*en P X q) := by
  let s := univ.image X
  let d := fun i : ℤ => (univ.filter fun x => E x ∧ ⌊b*X x⌋ = i).image X
  let u := fun (v : ℝ) (i : ℤ) => hist P X v * flag (v ∈ d i)
  have hn (v : ℝ) (_ : v ∈ s) (i : ℤ) : 0 ≤ u v i :=
    mul_nonneg (hist_nn ..) (flag_nonneg _)
  have ha (v : ℝ) (_ : v ∈ s) : Budget q (u v) (hist P X v ^ q) := by
    have hc := (point hq ⌊b*v⌋).mul (fun _ => flag_nonneg _) (hist_nn P X v)
    rw [mul_one] at hc
    refine hc.mono (by linarith) (fun i => mul_nonneg (hist_nn ..) (flag_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left (flag_mono ?_) (hist_nn ..))
    intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2.2
  have ho (i : ℤ) : ((s.filter (fun v => u v i ≠ 0)).card:ℝ) ≤ B := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h i)
    intro v hv
    by_contra hh
    exact (mem_filter.mp hv).2 (by simp [u,show v ∉ d i from hh])
  refine (collect hq.le hn hb ho ha).mono (by linarith)
    (batch_nn P _ (fun _ => flag_nonneg _)) ?_
  intro i
  have he : ∑ v ∈ s, u v i = P.E (fun x => flag (X x ∈ d i)) :=
    hist_sum P X (fun v => flag (v ∈ d i))
  rw [he]
  apply P.mono
  intro x
  rw [← flag_and]
  exact flag_mono (fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

variable {α : Type} [Fintype α] {A : Alphabet α} {n M J k : ℕ} {β δ : ℝ}
    {S : Test A β δ} {s : Finset ℕ}

def smallCost (A : Alphabet α) (β q δ : ℝ) (n : ℕ) :=
  exp (3*δ*n) ^ (q-1) * Renyi.Z A β⁻¹ q n

lemma block_en (A : Alphabet α) (hb : 1 < β) (hq : 1 < q) (n : ℕ) :
    en (wordLaw A n) (block A β n) q = Renyi.Z A β⁻¹ q n := by
  rw [← exact_en]
  apply le_antisymm
  · apply en_refine _ _ hq
    intro x y he
    exact mul_left_cancel₀ (amp_pos hb).ne' he
  apply en_refine _ _ hq
  intro x y he
  simp only [block,he]

lemma sub_budget (hq : 1 < q) (h : S.thin n M J s k) :
    Budget q (batch (wordLaw A n) (Orders.bin A β n)
      (fun x => flag (S.allowed M J s k x))) (smallCost A β q δ n) := by
  rw [smallCost,← block_en A S.hb hq n]
  exact thin_budget hq _ _ _ _ (exp_pos _).le h

end
end Astra.Free
