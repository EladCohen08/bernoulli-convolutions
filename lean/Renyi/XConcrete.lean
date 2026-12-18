import Renyi.XCheck

/-! # Explicit transfer bound for a smoothed cosine at two thirds -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Cert
open Astra.Dyad.Path

def u : ℝ := 96158/100000
lemma u_pos : 0 < u := by norm_num [u]
lemma u_lt : u < 1 := by norm_num [u]

lemma q_trace (z : ℝ) : ∑ i : Letter, q (coord (step i z)) = h (coord z) := by
  refine trace_poly (A := fun t => 1035365 + 30638*t - 2410*t^2 + 1016*t^3)
    (B := fun t => 571217 - 29420*t + 6096*t^2 - 1888*t^3)
    (C := fun t => -65944 + 14688*t - 4752*t^2 + 1600*t^3) ?_ ?_ z
  · intro x
    unfold q cub
    ring
  intro x
  unfold h dbl
  ring

lemma smooth_sq (z : ℝ) :
    smoothed u z ^ 2 = (51921+48079*coord z)/100000 := by
  rw [smoothed,sq_sqrt (add_nonneg (sub_nonneg.mpr u_lt.le)
    (mul_nonneg u_pos.le (sq_nonneg _))),coord,cos_two_mul,u]
  ring

lemma cert_transfer :
    Transfer (Astra.Dyad.Path.fee u) (fun z => q (coord z)) (fun z => h (coord z))
      (199999/100000) := by
  refine ⟨by norm_num,by norm_num,fun z => h_one (coord_bound z),q_trace,?_⟩
  intro z
  have hq := q_pos (coord_bound z)
  change exp (-Astra.Dyad.Path.fee u z) * h (coord z) ≤ (199999/100000)*q (coord z)
  apply le_of_sq_le_sq _ (by positivity)
  rw [fee_exp u_pos u_lt,mul_pow,smooth_sq,mul_pow,div_pow]
  linarith only [check (coord_bound z)]

theorem explicit_translated : Translated (3/2) (Astra.Dyad.Path.fee u) :=
  (suitable u_pos u_lt).translated_of_transfer cert_transfer

end Cert

end
end Astra.Dyad
