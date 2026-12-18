import Renyi.OLattice

/-! # A variance reward for spreading through a sparse set of children -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
noncomputable section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
variable {B D r V : ℝ} (P : ι → Law Ω) {Y : ι → Ω → ℝ}

lemma reward_exp (hr : 0 ≤ r) (hv : 0 ≤ V) (hu : V ≤ 4) :
    exp (r*V) ≤ 1 + exp (5*r)*V := by
  have h0 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(r*V))) (exp_pos (r*V)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h0
  have h1 : exp (r*V)*r ≤ exp (5*r) := by
    refine (mul_le_mul_of_nonneg_left (show r ≤ exp r by linarith [Real.add_one_le_exp r]) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]; nlinarith
  linarith only [h0,mul_le_mul_of_nonneg_right h1 hv]

def fare (B r : ℝ) (N : ℕ) := 10*latticeC + 164480 * (exp (5*r) / B) * N

lemma fare_pos (hb : 0 < B) (r : ℝ) (N : ℕ) : 0 < fare B r N := by
  unfold fare
  have : 0 < latticeC := zero_lt_one.trans_le latticeC_one
  positivity

theorem stein_grid (hY : ∀ i, (P i).E (Y i) = 0) (hm : ∀ i x, |Y i x| ≤ B⁻¹)
    (hv : sumVar P Y ≤ 4) (hb : 1 ≤ B) (hd : 1/4 ≤ D) (hu : D ≤ 1/2)
    (hr : 0 ≤ r) {u : ℤ} {s : Finset ℤ} (h : ∀ v ∈ s, |(u:ℝ) - v/B| ≤ 2) (z : ℝ) :
    exp (r*sumVar P Y) * (bundle P).E
      (fun x => ∑ v ∈ s, pot 1 (B*(z+acc Y x)-D*v)) ≤ fare B r s.card * pot 1 (z-D*u) := by
  let Q := bundle P
  let G := fun v : ℤ => fun x : ι → Ω => pot 1 (B*(z+acc Y x)-D*v)
  let W := Q.E (fun x => ∑ v ∈ s, G v x)
  let M := pot 1 (z-D*u)
  have h0 : 0 < B := by linarith
  have hW : 0 ≤ W := Q.nonneg fun _ => sum_nonneg fun _ _ => (pot_pos one_pos _).le
  have ha : W ≤ latticeC * (10*M) := by
    refine (Q.mono (fun x => lattice_local hb hd hu h (z+acc Y x))).trans ?_
    rw [Q.mul]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans latticeC_one)
    simp only [show ∀ x, z+acc Y x-D*u = z-D*u+acc Y x from fun x => by ring]
    exact potential_crude P hY one_pos le_rfl hv _
  have h1 (v) (hs : v ∈ s) : sumVar P Y * Q.E (G v) ≤ 164480 * B⁻¹ * M := by
    let a := (B*z-D*v)/B
    have he : G v = fun x => pot B⁻¹ (a+acc Y x) := by
      ext x
      rw [← pot_rescale (inv_pos.mpr h0)]
      unfold G a
      congr 1
      field_simp
      ring
    rw [he]
    have h2 := potential_step P hY (inv_pos.mpr h0) (inv_le_one_of_one_le₀ hb) hm hv a
    have h3 : pot 1 a ≤ 4*M := pot_near one_pos (grid_dist h0 hd hu (h _ hs) z)
    linarith only [h2,mul_le_mul_of_nonneg_left h3 (inv_pos.mpr h0).le]
  have h2 : sumVar P Y * W ≤ (s.card:ℝ)*(164480 * B⁻¹ * M) := by
    unfold W
    rw [Q.sumE s G,mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h1
  have hV : 0 ≤ sumVar P Y := sum_nonneg fun _ _ => Law.nonneg _ fun _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_right (reward_exp hr hV hv) hW).trans ?_
  change _ ≤ fare B r s.card * M
  rw [add_mul,one_mul,mul_assoc,fare,div_eq_mul_inv]
  linarith only [ha,mul_le_mul_of_nonneg_left h2 (exp_pos (5*r)).le]

end
end Astra.Orders
