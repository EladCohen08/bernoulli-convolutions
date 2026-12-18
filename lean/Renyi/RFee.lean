import Renyi.RUniform
import Renyi.CBinary

/-! # Summability for a smoothed absolute cosine at the ratio two thirds -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open Dyad.Path
variable {u v K : ℝ} {k : ℝ → ℝ}

lemma good_gentle (h : Suitable k K) : ∃ L : ℝ, 0 ≤ L ∧ Gentle (3/2) k L :=
  ⟨_,div_nonneg h.knn (by norm_num),gentle_of_lip (by norm_num) h.knn h.lip⟩

lemma good_align (h : Suitable k K) : ∃ A : ℝ, Tidy (3/2) k A ∧ Align (3/2) k A := by
  obtain ⟨L,hL,hl⟩ := good_gentle h
  let A := max 1 (max K L)
  have ht : Tidy (3/2) k A := tidy_of_gentle hL hl h.zero h.nonneg h.cap
  have h1 : A ≤ A+2*L := by linarith
  exact ⟨A+2*L,⟨ht.apos.trans h1,ht.pos,fun t => (ht.cap t).trans h1,
    fun n t h0 => (ht.tail n t h0).trans h1⟩,rational_align h hl hL (by linarith [ht.apos])⟩

lemma fee_controls (hu : 0 < u) (hv : u < 1) : ∃ C, Controls (Dyad.Path.fee u) C := by
  obtain ⟨C,h⟩ := penalty_controls Dyad.Path.fair (Q := 1) one_pos hu hv
  refine ⟨2*C,mul_pos (by norm_num) h.const,(suitable hu hv).nonneg,fun x => ?_⟩
  rw [Dyad.Path.fee]
  linarith only [h.lower x]

lemma fee_add (hu : 0 < u) (hv : u < 1) : ∃ D, 0 < D ∧ AddCost (Dyad.Path.fee u) D := by
  have h := sub_pos.mpr hv
  refine ⟨2*(3/(1-u)^2),by positivity,fun x y => ?_⟩
  unfold Dyad.Path.fee
  linarith only [penalty_add Dyad.Path.fair 1 hu hv x y]

lemma fee_slack (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x, Dyad.Path.fee u x ≤ q*Dyad.Path.fee v x := by
  have h := slack_range hu huv hv
  refine ⟨_,h.1,h.2,fun x => ?_⟩
  unfold Dyad.Path.fee
  linarith only [penalty_slack Dyad.Path.fair 1 hu huv hv x]

lemma three_halves : ∃ F, Fourier.AlgBase (3/2) F := by
  obtain ⟨ha,hd⟩ := Regularity.power_arithmetic (l := 2/3) (by norm_num)
    (by norm_num) (n := 1) one_pos (r := 2/3) (by norm_num)
  obtain ⟨h1,h2⟩ := Renyi.nonexceptional (by norm_num) (by norm_num) hd
  rw [show (3/2:ℝ) = (2/3:ℝ)⁻¹ by norm_num]
  exact base_exists (by norm_num) ha.inv h1 h2

theorem fee_shells_of (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hs : Dyad.Translated (3/2) (Dyad.Path.fee u)) :
    SummableShells (3/2) (Dyad.Path.fee v) := by
  have hu1 := huv.trans hv
  have hv0 := hu.trans huv
  have h := suitable hv0 hv
  obtain ⟨A,ht,ha⟩ := good_align h
  obtain ⟨C,hc⟩ := fee_controls hv0 hv
  obtain ⟨D,hd,hk⟩ := fee_add hv0 hv
  obtain ⟨q,hq,hq1,hkl⟩ := fee_slack hu huv hv
  obtain ⟨L,hL,hl⟩ := good_gentle (suitable hu hu1)
  obtain ⟨F,hb⟩ := three_halves
  have he : Function.Even (Dyad.Path.fee v) := fun t => by rw [Dyad.Path.fee,Dyad.Path.fee,penalty_even Dyad.Path.fair 1 v t]
  exact shells hb.one_lt (by norm_num) hc hd h.zero hk (algebraic_windows hb hc)
    ((algebraic_forced hb hc).diverges he) ht he ha hq hq1 hl hL hkl hs

theorem fee_shells : ∃ v : ℝ, 0 < v ∧ v < 1 ∧ SummableShells (3/2) (Dyad.Path.fee v) := by
  obtain ⟨u,hu,hu1,hs⟩ := exists_translated
  obtain ⟨v,huv,hv⟩ := exists_between hu1
  exact ⟨v,hu.trans huv,hv,fee_shells_of hu huv hv hs⟩

end
end Astra.Translate
