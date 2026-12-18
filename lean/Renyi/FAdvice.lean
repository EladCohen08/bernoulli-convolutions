import Renyi.FTotal
import Renyi.FTally

/-! # Advice from the original law for a biased sample -/
open Real Finset
open scoped Classical
namespace Astra.Free
open Square
noncomputable section

variable {Ω Γ C : Type} [Fintype Ω] [Fintype Γ] (P : Law Ω) (β : ℝ) (X : Ω → ℝ)
  (L η : ℝ) (R : Law Γ) (f : Γ → Ω) (j : ℕ)

def rate (j : ℕ) := R.pr (fun x => onEither P β X L η j (f x))
def escapes (j : ℕ) := R.pr (fun x => failEither P β X L η j (f x))
def adviceCenter (g : Γ → Bool) (x : Γ) :=
  16 * β * center P β X L η (g x) j (f x)

variable {P β X L η R f j} {g : Γ → Bool} {c : Γ → C} {ξ : ℝ} {m U : ℕ}

omit [Fintype Γ] in
lemma consult (hb : 1 < β) (x : Γ)
    (ha : ¬active P β X L η (g x) j (f x)) (he : ¬failEither P β X L η j (f x)) :
    m * |residual β (X ∘ f) j (adviceCenter P β X L η f j g) x| ≤
      m * (16*β*(2*η)) := by
  have hn : |β^j*X (f x) - center P β X L η (g x) j (f x)| ≤ 2*η :=
    le_of_not_gt (fun h => he ⟨g x,ha,h⟩)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh : residual β (X ∘ f) j (adviceCenter P β X L η f j g) x =
      (16*β)*(β^j*X (f x) - center P β X L η (g x) j (f x)) := by
    simp only [residual,level,Function.comp_apply,adviceCenter,pow_succ]; ring
  rw [hh,abs_mul,abs_of_pos (by positivity : 0 < 16*β)]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

omit [Fintype Γ] in
lemma advice_reads (hf : Reads c g)
    (hd : Reads c (fun x => grid β (g x) j (X (f x)))) :
    Reads c (adviceCenter P β X L η f j g) := by
  intro x y he
  have hh := hd x y he
  simp only [adviceCenter,hf x y he] at hh ⊢
  rw [center_reads (P := P) (L := L) (η := η) (β := β) (X := X) (g := g y) (j := j)
      (f x) (f y) hh]

lemma advise (hb : 1 < β) (hf : Fine β (X ∘ f) j c) (hξη : ξ ≤ η)
    (hη : m*(16*β*(2*η)) ≤ 1/16) (hξ : m*(16*β*(2*ξ)) ≤ mesh U) :
    Nonempty (Advice R β (X ∘ f) m j U c (rate P β X L η R f j)
      (rate P β X L ξ R f j)
      (rate P β X L ξ R f j + escapes P β X L η R f j + escapes P β X L ξ R f j)
      (escapes P β X L η R f j)) := by
  obtain ⟨g,hg,hd⟩ := select_grid hb hf
  let a := fun x => active P β X L η (g x) j (f x)
  let b := fun x => (onEither P β X L ξ j (f x) ∨ failEither P β X L η j (f x)) ∨
    failEither P β X L ξ j (f x)
  let e := fun x => failEither P β X L η j (f x)
  refine ⟨a,b,e,adviceCenter P β X L η f j g,adviceCenter P β X L ξ f j g,
    ?_,advice_reads hg hd,advice_reads hg hd,?_,?_,?_,le_rfl,?_,?_,?_⟩
  · intro x y he
    have hh := hd x y he
    simp only [a,hg x y he,Function.comp_apply] at hh ⊢
    exact active_reads (P := P) (L := L) (η := η) (β := β) (X := X) (g := g y) (j := j)
      (f x) (f y) hh
  · exact prob_le R fun x hx => ⟨g x,hx⟩
  · exact prob_le R fun x hx => ⟨g x,small_active hξη _ hx⟩
  · exact (union_le R _ _).trans (add_le_add (union_le R _ _) le_rfl)
  · exact fun x ha he => (consult (m := m) (g := g) hb x ha he).trans hη
  · exact fun x ha he => (consult (m := m) (g := g) hb x ha
      (fun h => he (.inl (.inr h)))).trans hη
  · intro x he
    have hn : ¬active P β X L ξ (g x) j (f x) := fun h => he (.inl (.inl ⟨g x,h⟩))
    exact (consult (m := m) (g := g) hb x hn (fun h => he (.inr h))).trans hξ

variable {B : ℝ} {k M J : ℕ}

lemma total_rate (hp : P.Full) (hb : 1 < β) (hL : 0 < L) (hk : 1 ≤ η*β^k)
    (hB : ∀ x, -log (P.w x) ≤ B) (R : Law Γ) (f : Γ → Ω) (M J : ℕ) :
    ∑ j ∈ Ico M J, rate P β X L η R f j ≤ 2*k*B / loss L := by
  unfold rate Law.pr
  rw [← R.sumE]
  exact R.le fun x => active_tally hp hb hL hk (f x) M J (hB _)

lemma total_escapes (hp : P.Full) (hb : 1 < β) (hL : 0 < L) (hk : 1 ≤ η*β^k)
    (hB : ∀ x, -log (P.w x) ≤ B) (R : Law Γ) (f : Γ → Ω) (M J : ℕ) :
    ∑ j ∈ Ico M J, escapes P β X L η R f j ≤ 2*k*B / L := by
  unfold escapes Law.pr
  rw [← R.sumE]
  exact R.le fun x => miss_tally hp hb hL hk (f x) M J (hB _)

end
end Astra.Free
