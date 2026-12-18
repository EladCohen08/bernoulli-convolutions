import Renyi.WCount

/-! # Resolving one of two prefixes inside a small difference interval -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section

variable {α : Type} [Fintype α] {A : Alphabet α} {β K ρ U : ℝ}
  {Q n : ℕ} (h : Size A β K) (hg : Gap A β ρ)
include h

lemma thin_event (n : ℕ) (E : Word α n → Prop)
    (he : ∀ x y, E x → E y → val A n β⁻¹ x = val A n β⁻¹ y) :
    (wordLaw A n).pr E ≤ exp (16*K)/β^n := by
  have hb := zero_lt_one.trans h.base
  by_cases ht : ∃ x, E x
  · obtain ⟨x,hx⟩ := ht
    refine le_trans (Law.mono _ (g := fun y => flag (val A n β⁻¹ y = val A n β⁻¹ x))
      (fun y => flag_mono fun hy => he y x hy hx)) ?_
    have hz : val A n β⁻¹ x ∈ Renyi.atoms A β⁻¹ n := mem_image_of_mem _ (mem_univ x)
    change hist (wordLaw A n) (val A n β⁻¹) (val A n β⁻¹ x) ≤ _
    rw [hist_eq,le_div_iff₀ (by positivity),mul_comm]
    exact h.peak hz
  have hn : ∀ x, ¬ E x := not_exists.mp ht
  exact Law.le _ (fun x => by rw [flag_false (hn x)]; positivity)

include hg in
lemma small_diff (hq : 0 < Q) (hu : 1 ≤ U) (hr : 1 ≤ U * angle Q * ρ) (n : ℕ) :
    ((twin A).iid (Fin n)).Small (fun _ => 1) (series β (phase A Q) n)
      (U*β^n) (exp (16*K)/β^n) := by
  intro z
  rw [← smallPr_eq,smallPr,zip_pr A β Q n (fun s => U*β^n * |s-z| ≤ 1/8),
    pairLaw,Law.pr,Law.prod_E]
  apply Law.le
  intro u
  apply thin_event h
  intro x y hx hy
  apply hg
  have hb := zero_lt_one.trans h.base
  have ht := angle_pos hq
  have hp : 0 < U := by linarith
  apply lt_of_mul_lt_mul_left _ (mul_pos hp ht).le
  rw [← mul_assoc,← abs_of_pos (by positivity : 0 < U*angle Q*β^n),← abs_mul]
  have h1 := (abs_le.mp ((abs_mul _ _).trans_le (by
    rw [abs_of_pos (show 0 < U*β^n by positivity)];exact hx) :
      |(U*β^n)*(angle Q*difVal A β⁻¹ n (u,x)-z)| ≤ 1/8))
  have h2 := (abs_le.mp ((abs_mul _ _).trans_le (by
    rw [abs_of_pos (show 0 < U*β^n by positivity)];exact hy) :
      |(U*β^n)*(angle Q*difVal A β⁻¹ n (u,y)-z)| ≤ 1/8))
  simp only [difVal] at h1 h2
  exact abs_lt.mpr (by constructor <;> linarith)

end
end Astra.Spacing
