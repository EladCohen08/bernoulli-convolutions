import Many.Certificate

/-! # A compatible difference is small in every completion -/
open NumberField Real Finset Height
open scoped Classical
namespace Astra.Many.Gaps
noncomputable section
variable {α K : Type} [Field K] (d : α → K) (x : K)

def diff (n : ℕ) (u v : Word α n) :=
  ∑ i : Fin n, x^(i:ℕ) * (d (u i) - d (v i))

def scaled (n : ℕ) (u v : Word α n) := (x⁻¹)^n * diff d x n u v

lemma front (n : ℕ) (u v : Word α (n+1)) :
    diff d x (n+1) u v = (d (u 0) - d (v 0)) +
      x * diff d x n (fun i => u i.succ) (fun i => v i.succ) := by
  unfold diff
  rw [Fin.sum_univ_succ,mul_sum]
  simp [pow_succ',mul_assoc]

lemma back (hx : x ≠ 0) (n : ℕ) (u v : Word α (n+1)) :
    scaled d x (n+1) u v = x⁻¹ *
      (scaled d x n (fun i => u i.castSucc) (fun i => v i.castSucc) +
        (d (u (Fin.last n)) - d (v (Fin.last n)))) := by
  unfold scaled diff
  rw [Fin.sum_univ_castSucc,pow_succ',mul_assoc,mul_add ((x⁻¹)^n)]
  simp [hx]

variable {x} (w : AbsoluteValue K ℝ) {M : ℝ}

lemma forward (hM : 0 ≤ M)
    (h : ∀ i j t, w t ≤ M → w (d i - d j + x * t) ≤ M)
    (n : ℕ) (u v : Word α n) : w (diff d x n u v) ≤ M := by
  induction n with
  | zero => simpa [diff]
  | succ n ih => rw [front]; exact h _ _ _ (ih _ _)

lemma reverse (hx : x ≠ 0) (hM : 0 ≤ M)
    (h : ∀ i j t, w t ≤ M → w (x⁻¹ * (t + (d i - d j))) ≤ M)
    (n : ℕ) (u v : Word α n) : w (scaled d x n u v) ≤ M := by
  induction n with
  | zero => simpa [scaled,diff]
  | succ n ih => rw [back d x hx]; exact h _ _ _ (ih _ _)

lemma ultrametric (hx : x ≠ 0) (hw : IsNonarchimedean w)
    (hM : 0 ≤ M) (hd : ∀ i j, w (d i - d j) ≤ M)
    {m n : ℕ} {u v : Word α m} {s t : Word α n}
    (he : scaled d x m u v = diff d x n s t) : w (scaled d x m u v) ≤ M := by
  rcases le_total (w x) 1 with hl|hl
  · rw [he]
    refine forward d w hM (fun i j y hy => (hw _ _).trans (max_le (hd i j) ?_)) n s t
    rw [map_mul]
    exact (mul_le_of_le_one_left (w.nonneg _) hl).trans hy
  · refine reverse d w hx hM (fun i j y hy => ?_) m u v
    rw [map_mul,map_inv₀]
    exact (mul_le_of_le_one_left (w.nonneg _) (inv_le_one_of_one_le₀ hl)).trans
      ((hw _ _).trans (max_le hy (hd i j)))

/-- Only places on the unit circle incur a factor m. -/
lemma arch (hx : x ≠ 0) (hM : 0 ≤ M) (hd : ∀ i j, w (d i - d j) ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n (u v : Word α m) (s t : Word α n),
      scaled d x m u v = diff d x n s t →
      w (scaled d x m u v) ≤ C * (if w x = 1 then (m:ℝ) else 1) := by
  rcases lt_trichotomy (w x) 1 with hl|hl|hl
  · let C := (M+1)/(1-w x)
    have hc : 0 < C := div_pos (by linarith) (by linarith)
    have hid : C*(1-w x) = M+1 := div_mul_cancel₀ _ (by linarith)
    refine ⟨C,hc,fun m n u v s t he => ?_⟩
    rw [he,ite_eq_right hl.ne,mul_one]
    refine forward d w hc.le (fun i j y hy => (w.add_le _ _).trans ?_) n s t
    rw [map_mul]
    linarith only [hd i j,hid,mul_le_mul_of_nonneg_left hy (w.nonneg x)]
  · refine ⟨M+1,by linarith,fun m n u v s t _ => ?_⟩
    rw [ite_eq_left hl,scaled,map_mul,map_pow,map_inv₀,hl,inv_one,one_pow,one_mul]
    refine (AbsoluteValue.sum_le w _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin m, M := by
        refine sum_le_sum fun i _ => ?_
        rw [map_mul,map_pow,hl,one_pow,one_mul]
        exact hd _ _
      _ ≤ _ := by simp; nlinarith
  · let C := (M+1)/(w x-1)
    have hc : 0 < C := div_pos (by linarith) (by linarith)
    have hid : C*(w x-1) = M+1 := div_mul_cancel₀ _ (by linarith)
    refine ⟨C,hc,fun m n u v s t _ => ?_⟩
    rw [ite_eq_right hl.ne',mul_one]
    refine reverse d w hx hc.le (fun i j y hy => ?_) m u v
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ (by linarith : 0 < w x)]
    exact (w.add_le _ _).trans (by linarith only [hd i j,hid,hy])

end
end Astra.Many.Gaps
