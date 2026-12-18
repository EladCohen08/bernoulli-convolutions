import Renyi.GAppend

/-! # Pass from block estimates to every prefix length -/
open Finset Real
open scoped Classical
namespace Astra.Resolution
open Square Orders
open Filter
noncomputable section

open Many (Alphabet)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l q χ : ℝ} {L : ℕ}

lemma Surplus.unblock (D : Grouping A l L) (hL : 0 < L) (hq : 1 < q) (hχ : 0 < χ)
    (h : Surplus D.A (l^L) q (L*χ)) : Surplus A l q χ := by
  obtain ⟨C,ε,_,he,hu⟩ := h
  obtain ⟨F,hF,ht⟩ := enlarge C D.pos D.pos
  let δ := ε/(2*L)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : δ*L = ε/2 := by unfold δ; field_simp
  let R := (q-1)*χ+δ
  have hR : 0 < R := by unfold R; have := sub_pos.mpr hq; positivity
  let H : ℝ := 5^(q-1)
  have hH : 0 < H := by unfold H; positivity
  have hdv : Tendsto (fun n : ℕ => n/L) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (j*L)] with n hn
    exact (Nat.le_div_iff_mul_le hL).mpr hn
  refine ⟨F,δ,hF,hd,?_⟩
  filter_upwards [hdv.eventually (hu.and (ht.and
    (eventually_slope (half_pos he) (2*log H + R*L))))] with n hn T hT
  let k := n/L
  let d := n%L
  have hnd : L*k+d = n := Nat.div_add_mod n L
  have htk : exp (F*k) ≤ T := le_trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.div_le_self n L : (k:ℝ) ≤ n) hF.le)) hT
  have h1 := hn.1 _ (hn.2.1 T htk).1
  have hc : 2*log H+R*L < ε/2*k := hn.2.2
  have h2 : moment A l q n T ≤ H * (H * moment D.A (l^L) q k (T*D.b)) := by
    rw [← hnd]
    exact (suffix_bound A l hq _ _ T).trans (mul_le_mul_of_nonneg_left
      (group_bound D hq k T) hH.le)
  refine h2.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h1 hH.le) hH.le).trans ?_)
  change H*(H*exp (-((q-1)*(L*χ)+ε)*k)) ≤ exp (-R*n)
  rw [← log_le_iff_le_exp (by positivity),log_mul hH.ne' (by positivity),
    log_mul hH.ne' (exp_pos _).ne',log_exp]
  have hn' : (L:ℝ)*k+d = n := by exact_mod_cast hnd
  have hd' : (d:ℝ) ≤ L := by exact_mod_cast (Nat.mod_lt n hL).le
  rw [← hn']
  have hR' : R*L = (q-1)*(L*χ) + ε/2 := by unfold R; rw [add_mul,heq];ring
  linarith only [hc,mul_le_mul_of_nonneg_left hd' hR.le,congrArg (· * (k:ℝ)) hR']

end
end Astra.Resolution
