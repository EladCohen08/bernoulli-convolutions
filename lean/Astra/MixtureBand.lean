import Astra.Envelope

/-! # The good part of the annular convolution bound

Center each fair step and push it into the test function. The count
k + j stays fixed as the number of remaining steps decreases.
-/
namespace Astra.Information
noncomputable section
variable {I : Set ℝ} {k : ℕ} {F : TestLaw}

lemma Mixture.average (h : Mixture I k F) (f g : ℝ → ℝ) :
    F (fun t => (f t + g t)/2) = (F f + F g)/2 := by
  induction h generalizing f g with
  | zero => simp
  | point => rfl
  | add _ _ ih ih' => simp only [Pi.add_apply,ih,ih']; ring
  | scale ha _ ih => simp only [Pi.smul_apply,smul_eq_mul,ih]; ring
  | shift x _ ih => exact ih (fun t => f (t+x)) (fun t => g (t+x))
  | @step k F x y _ _ ih =>
    unfold fair translate
    rw [ih (fun t => f (t+x)) (fun t => g (t+x)),ih (fun t => f (t+y)) (fun t => g (t+y))]
    ring

def testAt (x s : ℝ) (u : ℝ → ℝ) := fun t => u ((x-t)/s)

lemma fair_test (h : Mixture I k F) (x s l r : ℝ) (u : ℝ → ℝ) :
    fair l r F (testAt x s u) =
      F (testAt (x-(l+r)/2) s (symAvg (|l-r|/s) u)) := by
  unfold fair translate
  rw [← h.average]
  apply congrArg F
  ext t
  unfold testAt symAvg
  rcases le_total r l with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    congr 3 <;> ring
  rw [abs_of_nonpos (sub_nonpos.mpr he),add_comm (u _)]
  congr 3 <;> ring

lemma translate_test (x s l : ℝ) (u : ℝ → ℝ) :
    translate l F (testAt x s u) = F (testAt (x-l) s u) := by
  unfold translate testAt
  apply congrArg F
  ext t
  rw [add_comm t l,← sub_sub]

theorem Mixture.contraction_bound {a s M : ℝ} (ha : 0 < a) (ha' : a ≤ 1/64)
    (hs : 0 < s) (hM : 0 ≤ M)
    (h : Mixture (Set.Icc (a*s) (1/64*s)) k F)
    {j : ℕ} {u v : ℝ → ℝ} (hv : Averaged a M j u v) (x : ℝ) :
    |F (testAt x s u)| ≤ M * saving a (k+j) * F (testAt x s v) := by
  induction h generalizing j u v x with
  | zero => simp
  | point y =>
    rw [zero_add]
    exact hv.pointwise hM (contraction_range ha ha').1.le _
  | add _ _ ih ih' =>
    rw [Pi.add_apply,Pi.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (ih hv x) (ih' hv x))
  | @scale k F d hd _ ih =>
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg hd,
      mul_left_comm _ d (F (testAt x s v))]
    exact mul_le_mul_of_nonneg_left (ih hv x) hd
  | shift l _ ih =>
    rw [translate_test,translate_test]
    exact ih hv _
  | @step k F l r hxy h ih =>
    have hd : |l-r| / s ∈ Set.Icc a (1/64) :=
      ⟨(le_div_iff₀ hs).mpr hxy.1,(div_le_iff₀ hs).mpr hxy.2⟩
    rw [fair_test h,fair_test h, show k + 1 + j = k + (j+1) by omega]
    exact ih (hv.step ha hd) _

end
end Astra.Information
#print axioms Astra.Information.Mixture.contraction_bound
