import Renyi.LDual

/-! # Exact pressure for orders from zero to one -/
open Real Finset Filter Topology
open scoped Classical
namespace Astra.Low
open Square Orders
open Many (Alphabet Word val)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ) {q : ℝ}

lemma full_energy_ge_one {Ω I : Type} [Fintype Ω] {P : Law Ω} (hp : P.Full)
    (c : Ω → I) (hq : q ≤ 1) : 1 ≤ en P c q := by
  rw [en_full hp]
  refine (P.const 1).symm.le.trans (P.mono fun x => ?_)
  have he : P.cell c x ≤ 1 := by rw [P.cell_eq]; exact P.le fun _ => flag_one _
  simpa only [one_rpow] using
    rpow_le_rpow_of_nonpos (P.cell_pos hp c x) he (sub_nonpos.mpr hq)

lemma append_mass {m n : ℕ} (x : Word α m) (y : Word α n) :
    (wordLaw A m).cell (val A m l) x * (wordLaw A n).cell (val A n l) y ≤
      (wordLaw A (m+n)).cell (val A (m+n) l) (Fin.append x y) := by
  simp only [Law.cell_eq,Law.pr,append_E,Many.append_value]
  rw [← Law.mul']
  refine Law.mono _ fun u => ?_
  rw [← Law.mul]
  refine Law.mono _ fun v => ?_
  rw [← flag_and]
  exact flag_mono fun h => by rw [h.1,h.2]

lemma small_append (hq : q ≤ 1) (m n : ℕ) :
    Renyi.Z A l q (m+n) ≤ Renyi.Z A l q m * Renyi.Z A l q n := by
  simp only [← exact_en,en_full (Free.full_word A _),append_E]
  rw [← Law.mul']
  refine Law.mono _ fun x => ?_
  rw [← Law.mul]
  refine Law.mono _ fun y => ?_
  have h1 := Law.cell_pos _ (Free.full_word A m) (val A m l) x
  have h2 := Law.cell_pos _ (Free.full_word A n) (val A n l) y
  rw [← mul_rpow h1.le h2.le]
  exact rpow_le_rpow_of_nonpos (mul_pos h1 h2) (append_mass A l x y) (sub_nonpos.mpr hq)

lemma exact_nonneg (hq : q ≤ 1) (n : ℕ) : 0 ≤ log (Renyi.Z A l q n) := by
  rw [← exact_en]
  exact log_nonneg (full_energy_ge_one (Free.full_word A n) _ hq)

lemma exact_subadd (hq : q ≤ 1) : Subadditive (fun n => log (Renyi.Z A l q n)) := by
  intro m n
  rw [← log_mul (Renyi.z_pos A l q m).ne' (Renyi.z_pos A l q n).ne']
  exact log_le_log (Renyi.z_pos ..) (small_append A l hq m n)

def exactPressure (q : ℝ) :=
  ⨅ n : ℕ, log (Renyi.Z A l q (n+1)) / ((n:ℝ)+1)

lemma exact_le (hq : q ≤ 1) {m : ℕ} (hm : 0 < m) :
    exactPressure A l q ≤ log (Renyi.Z A l q m) / m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.cast_succ]
    exact ciInf_le (f := fun j : ℕ => log (Renyi.Z A l q (j+1)) / ((j:ℝ)+1))
      ⟨0,by rintro _ ⟨j,rfl⟩; exact div_nonneg (exact_nonneg A l hq _) (by positivity)⟩ m

theorem exact_limit (hq : q ≤ 1) :
    Tendsto (fun n : ℕ => log (Renyi.Z A l q n)/n) atTop (𝓝 (exactPressure A l q)) := by
  have he : (exact_subadd A l hq).lim = exactPressure A l q := by
    rw [Subadditive.lim,exactPressure,iInf]
    congr 1
    ext r
    constructor
    · rintro ⟨(_|n),hn,rfl⟩
      · simp at hn
      · exact ⟨n,by simp⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n+1,by simp,by simp⟩
  rw [← he]
  exact (exact_subadd A l hq).tendsto_lim
    ⟨0,by rintro _ ⟨n,rfl⟩; exact div_nonneg (exact_nonneg A l hq n) (by positivity)⟩

end
end Astra.Low
