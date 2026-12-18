import Renyi.MTable

/-! # Entropy lost at a cut, from both sides -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Table
noncomputable section
variable {Ω X Y : Type} [MeasurableSpace Ω]
    (A : Table Ω X) (B : Table Ω Y) (P : Measure Ω) [IsProbabilityMeasure P]

lemma mono (h : ∀ x y, A.read x = A.read y → B.read x = B.read y) :
    B.H P ≤ A.H P := by
  refine integral_mono_ae (B.integrable_surprise P) (A.integrable_surprise P) ?_
  filter_upwards [A.positive P] with x hx
  exact neg_le_neg (log_le_log hx (measureReal_mono (fun y hy => h y x hy)
    (measure_ne_top _ _)))

lemma few {K : ℝ} (hk : 0 < K)
    (hh : ∀ z ∈ B.pool, ∃ L : Finset X, L.card ≤ K ∧
      ∀ x, B.read x = z → A.read x ∈ L) :
    A.H P ≤ B.H P + log K := by
  choose L hL hmem using fun z => show ∃ L : Finset X, L.card ≤ K ∧
      ∀ x, B.read x = z → A.read x ∈ L from by
    by_cases hz : z ∈ B.pool
    · exact hh z hz
    exact ⟨∅,by simpa using hk.le,fun x hx => (hz (hx ▸ B.mem x)).elim⟩
  let w (a : X) := ∑ z ∈ B.pool, if a ∈ L z then B.mass P z/K else 0
  have hw (z) : 0 ≤ B.mass P z/K := div_nonneg measureReal_nonneg hk.le
  have he : ∑ a ∈ A.pool, w a ≤ 1 := by
    unfold w
    rw [sum_comm,← B.total P]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hf : ((A.pool.filter fun a => a ∈ L z).card:ℝ) ≤ K :=
      (Nat.cast_le.mpr (card_le_card (fun _ ha => (mem_filter.mp ha).2))).trans (hL z)
    exact (mul_le_mul_of_nonneg_right hf (hw z)).trans_eq (mul_div_cancel₀ _ hk.ne')
  have hn (a) z : 0 ≤ if a ∈ L z then B.mass P z/K else 0 := by
    split <;> first | exact hw z | exact le_rfl
  have hl (x) : B.mass P (B.read x)/K ≤ w (A.read x) := by
    refine le_trans ?_ (single_le_sum (f := fun z => if A.read x ∈ L z then B.mass P z/K else 0)
      (fun z _ => hn _ z) (B.mem x))
    rw [ite_eq_left (hmem _ x rfl)]
  have hp := (B.positive P).mono fun x hx => (div_pos hx hk).trans_le (hl x)
  refine (A.gibbs P (fun _ _ => sum_nonneg fun _ _ => hn _ _) he hp).trans ?_
  rw [H,← show (∫ _ : Ω, log K ∂P) = log K by simp,← integral_add
    (B.integrable_surprise P) (integrable_const _)]
  refine integral_mono_ae (A.integrable P (fun z => -log (w z)))
    ((B.integrable_surprise P).add (integrable_const _)) ?_
  filter_upwards [B.positive P] with x hx
  have ha := log_le_log (div_pos hx hk) (hl x)
  rw [log_div hx.ne' hk.ne'] at ha
  change -log (w (A.read x)) ≤ -log (B.mass P (B.read x)) + log K
  linarith

def joint : Table Ω (X × Y) where
  read x := (A.read x,B.read x)
  pool := A.pool ×ˢ B.pool
  mem x := mem_product.mpr ⟨A.mem x,B.mem x⟩
  event z := by
    simp only [Prod.ext_iff]
    exact (A.event _).inter (B.event _)

lemma subadd : (A.joint B).H P ≤ A.H P + B.H P := by
  let w (z : X × Y) := A.mass P z.1 * B.mass P z.2
  have hw (z) : 0 ≤ w z := mul_nonneg measureReal_nonneg measureReal_nonneg
  have ht : ∑ u ∈ (A.joint B).pool, w u = 1 := by
    change ∑ u ∈ A.pool ×ˢ B.pool, w u = 1
    rw [sum_product]
    simp only [w,← mul_sum,B.total P,mul_one,A.total P]
  have hp : ∀ᵐ x ∂P, 0 < w ((A.joint B).read x) :=
    ((A.positive P).and (B.positive P)).mono fun _ h => mul_pos h.1 h.2
  refine ((A.joint B).gibbs P (fun z _ => hw z) ht.le hp).trans_eq ?_
  rw [H,H,← integral_add (A.integrable_surprise P) (B.integrable_surprise P)]
  apply integral_congr_ae
  filter_upwards [A.positive P,B.positive P] with x hx hy
  change -log (A.mass P (A.read x) * B.mass P (B.read x)) =
    -log (A.mass P (A.read x)) + -log (B.mass P (B.read x))
  rw [log_mul hx.ne' hy.ne',neg_add]

lemma quasi {D : ℝ} (hd : 0 < D)
    (hh : ∀ x, (A.joint B).mass P ((A.joint B).read x) ≤
      D*(A.mass P (A.read x)*B.mass P (B.read x))) :
    A.H P + B.H P ≤ (A.joint B).H P + log D := by
  rw [H,H,H,← integral_add (A.integrable_surprise P) (B.integrable_surprise P),
    ← show (∫ _ : Ω, log D ∂P) = log D by simp,
    ← integral_add ((A.joint B).integrable_surprise P) (integrable_const _)]
  refine integral_mono_ae ((A.integrable_surprise P).add (B.integrable_surprise P))
    (((A.joint B).integrable_surprise P).add (integrable_const _)) ?_
  filter_upwards [A.positive P,B.positive P,(A.joint B).positive P] with x hx hy hz
  have he := log_le_log hz (hh x)
  rw [log_mul hd.ne' (mul_pos hx hy).ne',log_mul hx.ne' hy.ne'] at he
  change A.surprise P x + B.surprise P x ≤ (A.joint B).surprise P x + log D
  unfold surprise
  linarith

end
end Astra.Stationary.Table
