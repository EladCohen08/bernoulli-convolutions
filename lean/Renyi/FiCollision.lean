import Renyi.FiGain

/-! # A single exact collision and a strict gap of growth rates -/
open Finset Real
open scoped Classical
namespace Astra.Fibres
open Square Orders Multifractal Scenery
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
open Renyi (atoms)
variable {α : Type} [Fintype α] {A : Alphabet α} {l β r : ℝ} {m n : ℕ}

lemma count_loss (u v : Word α n) (hne : u ≠ v) (he : val A n l u = val A n l v) :
    Low.rates A l 0 < log (Fintype.card α) := by
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    exact hne (Subsingleton.elim ..)
  have h : (atoms A l n).card < (univ : Finset (Word α n)).card :=
    lt_of_le_of_ne card_image_le (fun h => hne
      (card_image_iff.mp h (mem_univ u) (mem_univ v) he))
  have hc : population A l n < (Fintype.card α : ℝ)^n := by
    simp only [card_univ,Many.Word,Fintype.card_fun,Fintype.card_fin] at h
    unfold population
    exact_mod_cast h
  have hlog := log_lt_log (zero_lt_one.trans_le (one_population A l n)) hc
  rw [log_pow] at hlog
  have hd : (n:ℝ) * Low.rates A l 0 ≤ log (population A l n) := by
    simpa [Low.discrete,Renyi.H,Renyi.Z,population] using Low.discrete_lower A l 0 hn
  exact lt_of_mul_lt_mul_left (hd.trans_lt hlog) (by positivity : (0:ℝ) ≤ n)

theorem word_gain (hl : |l| = β⁻¹) (hb : 1 < β) (hh : log β < Low.rates A l 0)
    (u v : Word α n) (hne : u ≠ v) (he : val A n l u = val A n l v) :
    Low.rates A l 0 - log β < wordRate A l (log β) := by
  have h1 : 0 ≤ Many.rate (escort A 0) l := by
    simpa [Low.rates] using Low.rates_nn (escort A 0) l 1
  have h := multiplicity_bound A hl hb hh (log_pos hb).le h1
  rw [sub_zero,sub_zero] at h
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left (count_loss u v hne he)
    (sub_pos.mpr hh)).trans_le h) ((log_pos hb).trans hh).le

open Density (NoOverlap)

lemma fair_collision (h : ¬ NoOverlap l) :
    ∃ n, ∃ u v : Word Bool n, u ≠ v ∧ val fair n l u = val fair n l v := by
  unfold NoOverlap at h
  push Not at h
  obtain ⟨n,ω,ξ,⟨i,hi,hne⟩,he⟩ := h
  refine ⟨n,Many.first n ω,Many.first n ξ,fun e => hne (congrFun e ⟨i,hi⟩),?_⟩
  rw [first_val,first_val]
  exact he

theorem beta_gain (hb : 1 < β) (hu : β < 2) (ha : IsAlgebraic ℚ β)
    (hp : ¬ IsPisot β) (hs : ¬ IsSalem β) :
    imageEntropy β - log β < expansionRate β ↔ ¬ NoOverlap β⁻¹ := by
  have hh := interval_surplus fair hb hu ha hp hs
  constructor
  · intro h hd
    have h0 : imageEntropy β = log 2 := by
      unfold imageEntropy fair
      rw [Low.rates,ite_eq_right ENNReal.zero_ne_top,ite_eq_right zero_ne_one,ENNReal.toReal_zero,
        Renyi.binary_h hd]
      norm_num
    have hi := (beta_counts hb hu ha hp hs).2.2.1
    rw [log_div (by norm_num) (by positivity)] at hi
    rw [h0] at h
    exact h.not_ge hi
  intro h
  obtain ⟨n,u,v,hne,he⟩ := fair_collision h
  have hg := word_gain (abs_of_pos (by positivity : 0 < β⁻¹)) hb hh u v hne he
  simpa [wordRate,escort_fair,expansionRate,imageEntropy] using hg

#print axioms beta_gain
#print axioms multiplicity_bound

end
end Astra.Fibres
