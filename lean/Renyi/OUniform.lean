import Renyi.OSaving

/-! # Uniform affinity estimate for arbitrary diffuse integer noise -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α}
    {β q a δ : ℝ}

/-- The estimate holds for every independent translation, with the same constants. -/
def Dispersed (A : Alphabet α) (β q δ g : ℝ) (m n : ℕ) :=
  ∀ {Ω S : Type} [Fintype Ω] [Fintype S] {P : Law Ω} {Z : Ω → ℤ},
  Noise P Z β δ n → ∀ (Q : Law S) (I : S → ℤ) (s : Finset ℤ),
    affinity s (density A β q n) (hist (Q.prod (P.iid (Fin m))) (travel Z I)) ≤
      √(coarse A β q n) * exp (-g*n)

theorem Slope.disperse (h : Slope A β q a) (hb : 1 < β) (hq : 1 < q)
    (hl : a < (q-1)*log β) (hδ : 0 < δ) :
    ∃ (g : ℝ) (L r : ℕ), 0 < g ∧ 0 < L ∧
      ∀ᶠ k in atTop, Dispersed A β q δ g (2^r) (L*(k+1)) := by
  obtain ⟨d,hd,hd'⟩ := h.sparse hb hq hl
  obtain ⟨J,hJ,hR,hcost⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop 2)).and
      (eventually_slope (half_pos hδ) (log 34+log 2+log 63)))).exists
  have he : economical (δ*J) := by unfold economical; linarith
  let θ := δ*J/(8*heat (β^J))/2
  have hθ : 0 < θ := by
    have hh := heat_pos (by linarith : 1 < β^J)
    unfold θ; positivity
  let g := min (δ/64) (d*θ/16)
  have hg : 0 < g := by unfold g; positivity
  have hg1 : 16*g ≤ d*θ := by linarith [show g ≤ d*θ/16 from min_le_right ..]
  have hg2 : 64*g ≤ δ := by linarith [show g ≤ δ/64 from min_le_left ..]
  have hJ' : Tendsto (fun i : ℕ => J*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hJ) tendsto_id
  obtain ⟨l,hl',hs⟩ := ((eventually_gt_atTop 0).and (hJ'.eventually (hd' g hg))).exists
  have hL := Nat.mul_pos hJ hl'
  obtain ⟨r,hr,hu⟩ := dyadic (β^(J*l)) (one_le_pow₀ hb.le)
  have ht : 0 < (2:ℝ)^r := by positivity
  have hm : (Fintype.card (Fin (2^(r+r))):ℝ) = ((2:ℝ)^r)^2 := by
    rw [Fintype.card_fin,pow_add,sq]; push_cast; rfl
  refine ⟨g,J*l,r+r,hg,hL,?_⟩
  filter_upwards [saving h hb hg hg1 hg2 hL hl' ht,eventually_slope hθ 4] with k hh hk
  intro Ω S _ _ P Z hn Q I s
  exact (scatter Q hb hq hd hθ hJ hl' hk.le he (by unfold θ; ring) hs hr hu hm hn I s hR).trans hh

end
end Astra.Orders
#print axioms Astra.Orders.Slope.disperse
