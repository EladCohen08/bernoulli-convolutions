import Renyi.MReference
import Renyi.MPath
import Renyi.MFlat

/-! # One representative per observed block label -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Path
open Orders Square
open Many (Word val first)
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {l : ℝ} (U : Path T l α)
    {P : Measure Ω} {m : ℕ} {b c η δ s : ℝ}

def pick (m : ℕ) (x : Ω) :=
  let : Nonempty (Word α m) := ⟨fun _ => U.A.left⟩
  Function.invFun (val U.A m l) (U.code.read m x)

def pathWord (m : ℕ) (x : Ω) (i : ℕ) := U.pick m ((T^[m])^[i] x)

lemma pick_eq (m : ℕ) (x : Ω) : val U.A m l (U.pick m x) = U.code.read m x := by
  let : Nonempty (Word α m) := ⟨fun _ => U.A.left⟩
  exact rep_eq (U.read_mem m x)

lemma read_pathWord (C : Grouping U.A l m) (k : ℕ) (x : Ω) :
    readWord C k (first k (U.pathWord m x)) = U.code.read (m*k) x := by
  have he (j : ℕ) : val C.A j (l^m) (first j (U.pathWord m x)) =
      Many.partialSum C.A (l^m) j (U.pathWord m x) := by
    rw [Many.partialSum,← Fin.sum_univ_eq_sum_range]
    rfl
  unfold readWord Orders.offset
  simp_rw [he,Many.partialSum]
  induction k with
  | zero =>
    have h : U.code.read 0 x = 0 := by change Many.partialSum U.A l 0 (U.symbols x) = _; simp [Many.partialSum]
    simp [h]
  | succ k ih =>
    rw [Nat.mul_succ,U.code.append,← ih,sum_range_succ,sum_range_succ]
    have he' : U.code.read m (T^[m*k] x) = C.c + C.b * C.A.d (U.pathWord m x k) := by
      rw [← C.digits,pathWord,pick_eq,Function.iterate_mul]
    rw [he']
    change _ = _ + l^(m*k) * _
    rw [pow_mul]
    ring

def missed (P : Measure Ω) (c : ℝ) (m : ℕ) :=
  {x | U.code.read m x ∉ U.code.common P c m}

lemma missed_meas (P : Measure Ω) (c : ℝ) (m : ℕ) :
    MeasurableSet (U.missed P c m) :=
  (U.code.meas m) (U.code.common P c m).measurableSet.compl

lemma obtain_law [IsProbabilityMeasure P] (he : 0 < η) (hc : 0 ≤ c)
    (h : η*exp (b*m) ≤ (U.code.common P c m).card) :
    ∃ R : Law (Word α m), R.Full ∧ (∀ x, R.cell (val U.A m l) x ≤ (2/η)*exp (-(b*m))) ∧
      ∀ x, exp (-(c*m + log 2 + U.code.size*m*(U.missed P c m).indicator 1 x)) ≤
        R.w (U.pick m x) := by
  let : Nonempty (Word α m) := ⟨fun _ => U.A.left⟩
  have hg : ∀ z ∈ U.code.common P c m, z ∈ Set.range (val U.A m l) := by
    intro z hz
    obtain ⟨u,_,hu⟩ := mem_image.mp (show z ∈ Renyi.atoms U.A l m from (mem_filter.mp hz).1)
    exact ⟨u,hu⟩
  obtain ⟨R,hR,hm,hy,hx⟩ := flat_law hg he h (U.code.common_size P c m)
    (U.card_bound m) (by positivity)
  refine ⟨R,hR,hm,fun x => ?_⟩
  by_cases hz : x ∈ U.missed P c m
  · rw [Set.indicator_of_mem hz,Pi.one_apply,mul_one,
      show -(c*m + log 2 + U.code.size*m) = -(c*m + U.code.size*m) - log 2 by ring,
      exp_sub,exp_log (by norm_num)]
    exact hx _
  rw [Set.indicator_of_notMem hz,mul_zero,add_zero,neg_add_rev,add_comm,← sub_eq_add_neg,
    exp_sub,exp_log (by norm_num)]
  exact hy _ (not_not.mp hz)

lemma weight_pathWord {R : Law (Word α m)}
    (hw : ∀ x, exp (-(c*m + log 2 + U.code.size*m*(U.missed P c m).indicator 1 x)) ≤
      R.w (U.pick m x))
    (hc : c*m + log 2 + U.code.size*m*δ ≤ (b+s)*m)
    (k : ℕ) {x : Ω} (hx : visits (T^[m]) (U.missed P c m) k x ≤ k*δ) :
    exp (-((b+s)*m*k)) ≤ (R.iid (Fin k)).w (first k (U.pathWord m x)) := by
  rw [Law.iid_w]
  let f (i : ℕ) := -(c*m + log 2 + U.code.size*m*
    (U.missed P c m).indicator 1 ((T^[m])^[i] x))
  refine le_trans (b := ∏ i : Fin k, exp (f i)) ?_
    (prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => hw ((T^[m])^[i.val] x)))
  rw [Fin.prod_univ_eq_prod_range (fun i => exp (f i)),← Real.exp_sum,exp_le_exp]
  unfold f
  rw [sum_neg_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have hn : 0 ≤ U.code.size*m := mul_nonneg U.code.size_nn (by positivity)
  unfold visits at hx
  linarith [mul_le_mul_of_nonneg_left hx hn,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)]

end
end Astra.Stationary.Path
