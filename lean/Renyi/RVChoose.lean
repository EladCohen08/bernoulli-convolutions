import Renyi.RVSlack

/-! # An absolutely continuous reweighting at any cost above the support slope -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

lemma choose_block (A : Alphabet α)
    (hl : |l| = β⁻¹) (hb : 1 < β) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β)
    (hh : log β < Low.rates A l 0)
    (h : ∀ t : ℝ, 0 < t → log β ≤ freeEnergy A l t + t*a) (hc : a < b) :
    ∃ m : ℕ, 0 < m ∧ ∃ (C : Grouping A l m) (R : Law (Word α m)) (hr : R.Full),
      R.E ((wordLaw A m).info (val A m l)) < b*m ∧
      law (Low.reweight C hr) (l^m) ≪ volume := by
  have hu := hl.trans_lt (inv_lt_one_of_one_lt₀ hb)
  have hn : l ≠ 0 := abs_pos.mp (hl.symm ▸ (by positivity : 0 < β⁻¹))
  obtain ⟨c,hc,hc'⟩ := exists_between hc
  obtain ⟨d,hd,hline⟩ := raise_line A hh h hc
  obtain ⟨ε,he,h1,h2⟩ : ∃ ε : ℝ, 0 < ε ∧ c+ε < b ∧ log β+2*ε < d := by
    obtain ⟨e,h',h''⟩ := exists_between (lt_min (sub_pos.mpr hc')
      (half_pos (sub_pos.mpr hd)))
    exact ⟨e,h',by linarith [(lt_min_iff.mp h'').1],by linarith [(lt_min_iff.mp h'').2]⟩
  obtain ⟨K,s,hK,hk⟩ := list_eventually A hn hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hk.and
    ((block_approximation A l hline he).and
      ((Renyi.cost_small (log K) s).eventually (eventually_lt_nhds he))))
  obtain ⟨m,hm,hm',hg⟩ := good_powers hb hp hs N
  obtain ⟨hL,⟨R,hr,hcost,hent⟩,hfee⟩ := hN m hm
  obtain ⟨C⟩ := grouping A l hm'
  have hm0 : 0 < (m:ℝ) := by positivity
  refine ⟨m,hm',C,R,hr,hcost.trans_lt (mul_lt_mul_of_pos_right h1 hm0),?_⟩
  have hL' := signed_rate_block C hr hn (by positivity) hL
  rw [log_mul hK.ne' (by positivity),log_rpow hm0] at hL'
  apply (Oriented.criterion _ (show |l^m| = (β^m)⁻¹ by rw [abs_pow,hl,inv_pow])
    (one_lt_pow₀ hb hm'.ne') (ha.pow _) (fun h => hg (Or.inl h))
    (fun h => hg (Or.inr h))).mpr
  rw [log_pow]
  linarith only [hL',hent,(div_lt_iff₀ hm0).mp hfee,mul_lt_mul_of_pos_right h2 hm0]

end
end Astra.Scenery
