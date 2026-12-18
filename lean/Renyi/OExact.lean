import Renyi.OImpossible

/-! # Exact coarse Rényi pressure in one dimension -/
open Finset Real Filter Topology
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {α : Type} [Fintype α] {A : Alphabet α} {β q a : ℝ}

/-- Only a subsequence of each block progression is used in the contradiction. -/
def Occasional (A : Alphabet α) (β : ℝ) :=
  ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, 0 < L → ∃ᶠ k in atTop,
    ∃ J : Finset ℕ, J.card ≤ K ∧ Delays (β^(L*(k+1))) (block A β (L*(k+1))) J

lemma occasional_of_bounded (hb : 1 < β) (hs : BoundedScales β A.d) : Occasional A β := by
  obtain ⟨K,hk,h⟩ := hs.delays (amp_pos hb)
  refine ⟨K,hk,fun L hl => Eventually.frequently (Eventually.of_forall fun k => ?_)⟩
  obtain ⟨J,hj,hd⟩ := h (L*(k+1)) (by positivity)
  rw [block_series A] at hd
  exact ⟨J,hj,hd⟩

theorem Slope.identify (h : Slope A β q a) (hb : 1 < β) (hq : 1 < q) (hs : Occasional A β) :
    a = (q-1)*min (log β) (Renyi.h A β⁻¹ q) := by
  have hq0 : 0 < q := by linarith
  have hq1 := sub_pos.mpr hq
  rw [mul_min_of_nonneg _ _ hq1.le]
  obtain ⟨h1,h2⟩ := h.ceiling hb hq
  apply (le_min h1 h2).eq_or_lt.resolve_right
  intro hl
  obtain ⟨hL,hE⟩ := lt_min_iff.mp hl
  obtain ⟨K,hK,hJ⟩ := hs
  let D := (q-1)*Renyi.h A β⁻¹ q - a
  have hD : 0 < D := sub_pos.mpr hE
  let δ := D / (16*K*(q-1))
  have hδ : 0 < δ := div_pos hD (by positivity)
  have hd : 4*δ*K*(q-1) = D/4 := by unfold δ; field_simp; norm_num
  obtain ⟨c,L,hc,hl',hy⟩ := h.young hb hq hL hδ
  let g := min δ (min (c/q) (D/(4*q)))
  have hg : 0 < g := by unfold g; positivity
  have hg1 : g ≤ δ := min_le_left ..
  have hg2 : g*q ≤ c := (le_div_iff₀ hq0).mp ((min_le_right ..).trans (min_le_left ..))
  have hg3 : g*(4*q) ≤ D := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans (min_le_right ..))
  have he := early_eventually (δ := δ) (K := K) (g := g) h hq (by
    change _ < D
    linarith only [hd,hg3,hD])
  have ht : Tendsto (fun k : ℕ => L*(k+1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hl')) tendsto_id
  have hB := (tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_ge_atTop 64)
  have hu := impossible_offer h hq hg hK
  obtain ⟨k,⟨J,hj,hj'⟩,hYoung,he',ha,hB',hu'⟩ := ((hJ L hl').and_eventually
    (hy.and (ht.eventually (he.and ((atom_discount hδ).and (hB.and hu)))))).exists
  exact hu' J hj _ (make_offer hb hq hδ hg hg2 hg1 (by positivity) hB' hj' hj he' ha hYoung)

theorem exact_rate (A : Alphabet α) (hb : 1 < β) (hq : 1 < q) (hs : Occasional A β) :
    Tendsto (fun n : ℕ => -log (coarse A β q n)/n) atTop
      (𝓝 ((q-1)*min (log β) (Renyi.h A β⁻¹ q))) := by
  obtain ⟨a,h⟩ := has_slope A hb hq
  rw [← h.identify hb hq hs]
  exact h

theorem algebraic_rate (A : Alphabet α) (hb : 1 < β) (ha : IsAlgebraic ℚ β) (hq : 1 < q) :
    Tendsto (fun n : ℕ => -log (coarse A β q n)/n) atTop
      (𝓝 ((q-1)*min (log β) (Renyi.h A β⁻¹ q))) := by
  have : Nonempty α := ⟨A.left⟩
  exact exact_rate A hb hq (occasional_of_bounded hb (algebraic_scales A.d hb ha))

end
end Astra.Orders
#print axioms Astra.Orders.Slope.identify
#print axioms Astra.Orders.algebraic_rate
