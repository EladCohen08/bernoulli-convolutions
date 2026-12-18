import Renyi.NRate
import Renyi.MPath
import Renyi.FProfile

/-! # Positive approximation of a possibly singular block law -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
open Orders Square
open Many (Alphabet Word val)
noncomputable section
variable {Ω α X : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l q : ℝ}
    (U : Path T l α) (P : Measure Ω) [IsProbabilityMeasure P]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma mix (R W : Law α) (hw : W.Full) (c : α → X) (h : 1 < q) :
    ∃ Q : Law α, Q.Full ∧ (∀ z, hist R c z ≤ 2*hist Q c z) ∧
      en Q c q ≤ 2*en R c q := by
  let δ := en R c q / 2
  have hd : 0 < δ := half_pos (en_pos R c q)
  have ht : δ ≤ 1/2 := div_le_div_of_nonneg_right (en_one R c h) (by norm_num)
  have hd' : 0 ≤ 1-δ := by linarith
  let Q : Law α := {
    w := fun i => (1-δ)*R.w i + δ*W.w i
    pos := fun i => add_nonneg (mul_nonneg hd' (R.pos i)) (mul_nonneg hd.le (W.pos i))
    total := by rw [sum_add_distrib,← mul_sum,← mul_sum,R.total,W.total]; ring }
  have he (z) : hist Q c z = (1-δ)*hist R c z + δ*hist W c z := by
    simp only [Q,hist,Law.pr,Law.E,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  refine ⟨Q,fun i => add_pos_of_nonneg_of_pos (mul_nonneg hd' (R.pos i)) (mul_pos hd (hw i)),
    fun z => ?_,?_⟩
  · rw [he]
    nlinarith [mul_nonneg hd.le (hist_nn W c z),hist_nn R c z]
  have hs (z : X) : hist Q c z ^ q ≤ (1-δ)*hist R c z ^ q + δ*hist W c z ^ q := by
    rw [he]
    exact (convexOn_rpow h.le).2
      (show hist R c z ∈ Set.Ici (0:ℝ) from hist_nn _ _ _)
      (show hist W c z ∈ Set.Ici (0:ℝ) from hist_nn _ _ _)
      hd' hd.le (sub_add_cancel _ _)
  refine (sum_le_sum (s := univ.image c) (fun z _ => hs z)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  change (1-δ)*en R c q + δ*en W c q ≤ _
  have hz : en R c q = 2*δ := by unfold δ; ring
  nlinarith [en_one W c h]

namespace Path

def wordTable (m : ℕ) : Table Ω (Word α m) where
  pool := univ
  read x := Many.first m (U.symbols x)
  mem _ := mem_univ _
  event z := ((Many.measurable_first _).comp U.measurable_symbols) (measurableSet_singleton z)

def blockLaw (m : ℕ) : Law (Word α m) :=
  ⟨(U.wordTable m).mass P,fun _ => measureReal_nonneg,(U.wordTable m).total P⟩

lemma block_hist (m : ℕ) (z : ℝ) :
    hist (U.blockLaw P m) (val U.A m l) z = U.code.mass P m z := by
  have he (x : Ω) : (U.code.table m).read x = val U.A m l ((U.wordTable m).read x) := by
    change Many.partialSum U.A l m (U.symbols x) = _
    rw [Many.partialSum,← Fin.sum_univ_eq_sum_range]
    rfl
  have hh := (U.wordTable m).fiber_sum (U.code.table m) P he z
  change _ = (U.code.table m).mass P z
  rw [hh]
  unfold hist Law.pr Law.E
  simp only [sum_filter,flag,mul_ite,mul_one,mul_zero]
  rfl

lemma block_en (m : ℕ) (q : ℝ) :
    en (U.blockLaw P m) (val U.A m l) q = U.code.Z P q m := by
  unfold en
  simp_rw [U.block_hist]
  rfl

lemma positive_block (m : ℕ) (h : 1 < q) :
    ∃ R : Law (Word α m), R.Full ∧
      (∀ z, U.code.mass P m z ≤ 2*hist R (val U.A m l) z) ∧
      en R (val U.A m l) q ≤ 2*U.code.Z P q m := by
  obtain ⟨R,hr,h1,h2⟩ := mix (U.blockLaw P m) _ (Free.full_word U.A m) (val U.A m l) h
  simp_rw [U.block_hist] at h1
  rw [U.block_en] at h2
  exact ⟨R,hr,h1,h2⟩

end Path
end
end Astra.Stationary
