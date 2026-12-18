import Renyi.FiPieces

/-! # A finite disjoint extension in the uncovered region -/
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

variable {S T : Finset (ℕ × ℝ)} {w z : ℕ × ℝ}

variable [MeasurableSpace α] [MeasurableSingletonClass α]
open Renyi (radius radius_pos)

def loadSum (l : ℝ) (T : Finset (ℕ × ℝ)) := ∑ w ∈ T, |l|^w.1

lemma fill_level (A : Alphabet α) (hl : l ≠ 0) (hu : |l| < 1) (hn : 0 < n)
    {D U : Set ℝ} (hs : D ⊆ (law A l).support)
    (hg : thickening (3 * radius |l| n) D ⊆ Uᶜ) :
    ∃ T, front A l T ∧ Disjoint (occupied A l T) U ∧
      volume.real D ≤ (8 * (1/(1-|l|))) * loadSum l T := by
  let R := radius |l| n
  have hr : 0 < R := radius_pos (abs_pos.mpr hl) hu _
  let b (w : ℕ × ℝ) := closedBall w.2 R
  let W (w : ℕ × ℝ) := closedBall w.2 (4*R)
  let L := ((atoms A l n).image (Prod.mk n)).filter (fun w => Disjoint (b w) U)
  obtain ⟨J,hj,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (L : Set (ℕ × ℝ)) Prod.snd (fun _ => R) R (fun _ _ => le_rfl) 4 (by norm_num)
  let T := (L.finite_toSet.subset hj).toFinset
  have he : (T : Set (ℕ × ℝ)) = J := Set.Finite.coe_toFinset _
  have hm (w) (hw : w ∈ T) : w.1 = n ∧ node A l w ∧ Disjoint (b w) U := by
    have hw' := hj (show w ∈ J by rwa [← he])
    obtain ⟨hh,hd'⟩ := mem_filter.mp hw'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    exact ⟨rfl,⟨hn,hv⟩,hd'⟩
  have hsub (w) (hw : w ∈ T) : piece A l w ⊆ b w := by
    have h := piece_bound A hl hu w
    rw [(hm w hw).1] at h
    exact h
  refine ⟨T,⟨fun w hw => (hm w hw).2.1,?_⟩,?_,?_⟩
  · rw [he]
    intro w hw z hz hne
    exact disjoint_apart hl hu (Disjoint.mono (hsub w (by rwa [← he] at hw))
      (hsub z (by rwa [← he] at hz)) (hd hw hz hne))
  · exact Set.disjoint_iUnion_left.mpr fun w =>
      Set.disjoint_iUnion_left.mpr fun hw => ((hm w hw).2.2).mono_left (hsub w hw)
  have hcover : D ⊆ ⋃ w ∈ T, W w := by
    intro x hx
    have hx' := hs hx
    rw [coding A hl hu] at hx'
    obtain ⟨ω,rfl⟩ := hx'
    let z := (n,read A l n ω)
    have hzb : Many.series A l ω ∈ b z :=
      piece_bound A hl hu z (reaches A hl hu n ω)
    have hzu : Disjoint (b z) U := by
      refine Set.disjoint_left.mpr fun y hy => hg (mem_thickening_iff.mpr ⟨_,hx,?_⟩)
      have h1 : dist y z.2 ≤ R := mem_closedBall.mp hy
      have h2 : dist (Many.series A l ω) z.2 ≤ R := mem_closedBall.mp hzb
      refine (dist_triangle_right _ _ z.2).trans_lt ?_
      change _ < 3*R
      linarith
    have hz : z ∈ L := mem_filter.mpr
      ⟨mem_image.mpr ⟨_,read_mem A l n ω,rfl⟩,hzu⟩
    obtain ⟨w,hw,hw'⟩ := hc z hz
    exact Set.mem_iUnion₂.mpr ⟨w,by rwa [← he] at hw,hw' hzb⟩
  refine (measureReal_mono hcover (T.isCompact_biUnion fun _ _ =>
    isCompact_closedBall _ _).measure_lt_top.ne).trans ((measureReal_biUnion_finset_le T W).trans ?_)
  rw [loadSum,mul_sum]
  refine sum_le_sum fun w hw => ?_
  unfold W
  rw [Real.volume_real_closedBall (by positivity),(hm w hw).1]
  unfold R radius
  exact le_of_eq (by ring)

end
end Astra.Fibres
