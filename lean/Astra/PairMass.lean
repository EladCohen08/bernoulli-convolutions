import Astra.Pairing

/-! # How much mass can remain after pairing?

Within a coarse cell, unpaired points can occupy at most three fine
cells around any unpaired point. Charge a light fine cell by its
conditional mass and charge heavy points directly to the information tail.
-/
open Finset Real
namespace Astra.Information
noncomputable section
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {B : Type*}

theorem total_by_cells (hw : ∀ x, 0 < w x) (c : Ω → B) (r : Ω → ℝ) :
    ∑ x, w x * (mass r c x / mass w c x) = ∑ x, r x := by
  have hid (x y) : w x * ((if c y = c x then r y else 0) / mass w c x) =
      (if c x = c y then w x else 0) * (r y / mass w c y) := by
    by_cases h : c y = c x
    · simp only [mass, h, ite_true]
    simp [h, Ne.symm h]
  unfold mass
  simp_rw [sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change ∑ x, w x * ((if c y = c x then r y else 0) / mass w c x) = _
  simp_rw [hid]
  rw [← sum_mul]
  exact mul_div_cancel₀ _ (mass_pos hw c y).ne'

def allowed (c : Ω → B) (b : Ω → ℤ) (x y : Ω) :=
  c x = c y ∧ 1 < |b x - b y|

private theorem sparse_mass (c : Ω → B) (b : Ω → ℤ) (r : Ω → ℝ)
    (hr : ∀ x, 0 ≤ r x) (hs : ∀ x y, 0 < r x → 0 < r y → ¬ allowed c b x y)
    (T : ℝ) (ht : 0 ≤ T) (x : Ω)
    (h : ∀ y, c y = c x → 0 < r y → mass r b y ≤ T) :
    mass r c x ≤ 3 * T := by
  by_cases hh : ∃ z, c z = c x ∧ 0 < r z
  · obtain ⟨z,hz,hp⟩ := hh
    let A := Icc (b z - 1) (b z + 1)
    have ha : A.card = 3 := by simp [A, Int.card_Icc]; omega
    calc
      mass r c x ≤ ∑ k ∈ A, ∑ y, if c y = c x ∧ b y = k then r y else 0 := by
        rw [sum_comm]
        refine sum_le_sum fun y _ => ?_
        by_cases hy : c y = c x ∧ 0 < r y
        · have hh := abs_le.mp (le_of_not_gt (fun h => hs y z hy.2 hp ⟨hy.1.trans hz.symm,h⟩))
          have hm : b y ∈ A := mem_Icc.mpr (by omega)
          simp [hy.1, hm]
        have hn : (if c y = c x then r y else 0) = 0 := by
          split <;> grind
        rw [hn]
        exact sum_nonneg fun i _ => by split <;> [apply hr; exact le_rfl]
      _ ≤ ∑ _k ∈ A, T := by
        refine sum_le_sum fun k _ => ?_
        by_cases he : ∃ y, c y = c x ∧ b y = k ∧ 0 < r y
        · obtain ⟨y,hy,rfl,hr'⟩ := he
          refine le_trans ?_ (h y hy hr')
          refine sum_le_sum fun v _ => ?_
          split_ifs <;> grind
        refine le_trans (b := 0) (sum_nonpos fun y _ => ?_) ht
        split <;> grind
      _ = 3 * T := by simp [ha]
  have hn (z) : (if c z = c x then r z else 0) = 0 := by split <;> grind
  simp [mass, hn, ht]

theorem residual_bound (hw : ∀ x, 0 < w x) (hw1 : ∑ x, w x = 1)
    (c : Ω → B) (b : Ω → ℤ) (u : ℝ) :
    ∃ r : Ω → ℝ, (∀ x, 0 ≤ r x ∧ r x ≤ w x) ∧ Paired (allowed c b) (w - r) ∧
      ∑ x, r x ≤ 3 * exp (-u) +
        ∑ x, if log (mass w c x) - log (mass w b x) < u then w x else 0 := by
  obtain ⟨r,hr,hm,hs⟩ := maximal_pairing (allowed c b)
    (fun x => by simp [allowed]) w (fun x => (hw x).le)
  let good := fun x => u ≤ log (mass w c x) - log (mass w b x)
  let v := fun x => if good x then r x else 0
  have hv (x) : 0 ≤ v x ∧ v x ≤ r x := by unfold v; split <;> grind
  have hsp (x y) (hx : 0 < v x) (hy : 0 < v y) :=
    hs x y (hx.trans_le (hv x).2) (hy.trans_le (hv y).2)
  have H (x) : mass v c x ≤ 3 * (exp (-u) * mass w c x) := by
    apply sparse_mass c b v (fun y => (hv y).1) hsp _
      (mul_nonneg (exp_pos _).le (mass_pos hw _ _).le)
    intro y hy hp
    have hg : good y := by by_contra he; simp [v, he] at hp
    have hg' := Real.exp_le_exp.mpr (show log (mass w b y) ≤ -u + log (mass w c y) by
      unfold good at hg; linarith)
    rw [exp_add, exp_log (mass_pos hw _ _), exp_log (mass_pos hw _ _)] at hg'
    have he : mass w c y = mass w c x := by simp only [mass, hy]
    rw [he] at hg'
    refine le_trans ?_ hg'
    exact sum_le_sum fun z _ => by split <;> [exact (hv z).2.trans (hr z).2; exact le_rfl]
  have hsum : ∑ x, v x ≤ 3 * exp (-u) := by
    rw [← total_by_cells hw c v]
    calc
      _ ≤ ∑ x, w x * (3 * exp (-u)) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (mass_pos hw c x)).mpr ?_) (hw x).le
        rw [mul_assoc]
        exact H x
      _ = _ := by rw [← sum_mul, hw1, one_mul]
  refine ⟨r,hr,hm,le_trans ?_ (add_le_add hsum le_rfl)⟩
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold v good
  split_ifs <;> grind

end
end Astra.Information
#print axioms Astra.Information.residual_bound
