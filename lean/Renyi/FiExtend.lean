import Renyi.FiFill

/-! # The excess volume survives discrete extensions -/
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

omit [MeasurableSingletonClass α] in
lemma piece_length (A : Alphabet α) (hl : l ≠ 0) (w : ℕ × ℝ) :
    volume.real (piece A l w) = |l|^w.1 * volume.real (law A l).support := by
  rw [piece,branch_volume (pow_ne_zero _ hl),abs_pow]

omit [MeasurableSingletonClass α] in
lemma occupied_le (A : Alphabet α) (hl : l ≠ 0) (T : Finset (ℕ × ℝ)) :
    volume.real (occupied A l T) ≤ loadSum l T * volume.real (law A l).support := by
  refine (measureReal_biUnion_finset_le T (piece A l)).trans ?_
  simp_rw [piece_length A hl,loadSum,sum_mul]
  exact le_rfl

lemma extend_front (hl : l ≠ 0) (hu : |l| < 1) (hS : front A l S) (hT : front A l T)
    (hd : Disjoint (occupied A l T) (occupied A l S)) :
    front A l (S ∪ T) ∧ loadSum l (S ∪ T) = loadSum l S + loadSum l T ∧
    volume.real (occupied A l (S ∪ T)) ≤
      volume.real (occupied A l S) + loadSum l T * volume.real (law A l).support := by
  have hd' (w) (hw : w ∈ S) (z) (hz : z ∈ T) : Disjoint (piece A l w) (piece A l z) :=
    Disjoint.mono (piece_occupied A l hw) (piece_occupied A l hz) hd.symm
  refine ⟨⟨fun w hw => (mem_union.mp hw).elim (hS.1 w) (hT.1 w),?_⟩,?_,?_⟩
  · rw [coe_union,Set.pairwise_union]
    exact ⟨hS.2,hT.2,fun w hw z hz _ =>
      ⟨disjoint_apart hl hu (hd' w hw z hz),disjoint_apart hl hu (hd' w hw z hz).symm⟩⟩
  · apply sum_union
    exact Finset.disjoint_left.mpr fun w hw hz =>
      (Set.disjoint_left.mp (hd' w hw w hz)) (piece_mem A hl hu w) (piece_mem A hl hu w)
  have he : occupied A l (S ∪ T) = occupied A l S ∪ occupied A l T := by
    ext x
    simp [occupied,or_and_right,exists_or]
  rw [he]
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (occupied_le A hl T))

lemma fill (hl : l ≠ 0) (hu : |l| < 1) (hS : front A l S) {δ : ℝ} (hd : 0 < δ)
    (hm : volume.real (occupied A l S) + δ ≤ volume.real (law A l).support) :
    ∃ T, front A l T ∧ Disjoint (occupied A l T) (occupied A l S) ∧
      δ/2 ≤ (8 * (1/(1-|l|))) * loadSum l T := by
  let E := (law A l).support \ occupied A l S
  have hc := occupied_compact A hl hu S
  have h := (compact_support A hl hu).measure_lt_top (μ := volume)
  have he : MeasurableSet E := Measure.isClosed_support.measurableSet.diff hc.measurableSet
  have hv : δ/2 < volume.real E := by
    unfold E
    rw [measureReal_sdiff (occupied_sub hl hu hS) hc.measurableSet h.ne]
    linarith
  have he' : volume E ≠ ∞ := ((measure_mono Set.sdiff_subset).trans_lt h).ne
  obtain ⟨D,hD,hc',hv'⟩ := he.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) he').mpr hv)
  obtain ⟨d,hp,hg⟩ := hc'.exists_thickening_subset_open hc.isClosed.isOpen_compl
    (fun _ hx => (hD hx).2)
  have ht := (tendsto_nhdsWithin_iff.mp (radius_limit (abs_pos.mpr hl) hu)).1.const_mul 3
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_lt_nhds (show 3*0 < d by simpa using hp)))).exists
  obtain ⟨T,hT,h1,h2⟩ := fill_level A hl hu hn (fun _ hx => (hD hx).1)
    ((thickening_mono hn'.le D).trans hg)
  exact ⟨T,hT,h1,((ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
    hc'.measure_lt_top.ne).mp hv').le.trans h2⟩

end
end Astra.Fibres
