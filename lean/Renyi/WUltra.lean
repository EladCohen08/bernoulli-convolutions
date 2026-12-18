import Renyi.WGauge

/-! # Small normalized differences are unbounded at a finite expanding place -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {β δ s t v : ℝ} {m n : ℕ} {A : Alphabet α}

lemma ultra_large (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A β ρ) (hb : 1 < β)
    (hd : 0 < δ) (D : Gauge β)
    (hu : ∀ x y, D.f (x+y) ≤ max (D.f x) (D.f y)) (M : ℝ) :
    ∃ t, Offset A β t ∧ |t| < δ ∧ M < D.f t := by
  by_contra! he
  have hp : 0 < β := by linarith
  let c := δ/2/β
  have hc : 0 < c := by unfold c; positivity
  have aux (k : ℕ) : ∀ x, Offset A β x → |x| < δ + k*c → D.f x ≤ M := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      intro x hx hx'
      by_cases hs : |x| < δ
      · exact he x hx hs
      obtain ⟨n,hn⟩ := hx
      obtain ⟨s,hl,hr,hv,_⟩ := padded_shifts h hb (half_pos hd) n
      change c < s at hl
      have hks : 0 ≤ (k:ℝ)*c := by positivity
      have hp' : 0 < s := hc.trans hl
      have hsp : |s| < δ := by rw [abs_of_pos hp'];linarith
      push_cast at hx'
      rcases le_total 0 x with ht|ht
      · rw [abs_of_nonneg ht] at hx' hs
        have hi := ih (x + -s) (hv.neg n le_rfl x hn) (by rw [abs_lt]; constructor <;> linarith)
        have e := (hu (x + -s) s).trans (max_le hi (he s hv.mem hsp))
        simpa using e
      · rw [abs_of_nonpos ht] at hx' hs
        have hi := ih (x+s) (hv n le_rfl x hn) (by rw [abs_lt]; constructor <;> linarith)
        have e := (hu (x+s) (-s)).trans (max_le hi (he (-s) hv.neg.mem (by rwa [abs_neg])))
        simpa using e
  obtain ⟨x,hx,hx'⟩ := D.unbounded A hb M
  obtain ⟨k,hk⟩ := exists_nat_gt (|x|/c)
  exact hx'.not_ge (aux k x hx (by linarith [(div_lt_iff₀ hc).mp hk]))

end
end Astra.Spacing
