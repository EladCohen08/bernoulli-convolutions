import Renyi.NMass
import Renyi.MCertificate

/-! # Near superadditivity of the order-q entropy under one-sided dependence -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary.Code
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} (C : Code T)
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {D K q : ℝ}

def Z (P : Measure Ω) (q : ℝ) (n : ℕ) := (C.table n).energy P q
def R (P : Measure Ω) (q : ℝ) (n : ℕ) := -log (C.Z P q n)/(q-1)
def hq (P : Measure Ω) (q : ℝ) := liminf (fun n : ℕ => C.R P q n / n) atTop

lemma zpos (P : Measure Ω) [IsProbabilityMeasure P] (q : ℝ) (n : ℕ) :
    0 < C.Z P q n := (C.table n).epos P q

lemma R_range (P : Measure Ω) [IsProbabilityMeasure P] (h : 1 < q) (n : ℕ) :
    0 ≤ C.R P q n ∧ C.R P q n ≤ C.size*n := by
  have hd := sub_pos.mpr h
  refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos (C.zpos P q n).le
    ((C.table n).ele P h))) hd.le,?_⟩
  have hc : 1 ≤ exp (C.size*n)^(q-1)*C.Z P q n :=
    ((C.table n).cardinal P h).trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (by positivity) (C.count n) hd.le) (C.zpos P q n).le)
  have he := log_nonneg hc
  rw [log_mul (by positivity) (C.zpos P q n).ne',log_rpow (exp_pos _),log_exp] at he
  exact (div_le_iff₀ hd).mpr (by linarith)

omit [IsProbabilityMeasure P] in
lemma Z_join (hT : Measurable T) (h : 1 < q)
    (hD : 0 < D) (hd : C.Decoupled P m D) (n : ℕ) :
    ((C.table m).joint (C.after hT m n)).energy P q ≤
      D^q*(C.Z P q m*C.Z P q n) := by
  unfold Table.energy Z
  change (∑ u ∈ C.pool m ×ˢ C.pool n, (P.real {x |
    (C.read m x,C.read n (T^[m] x)) = u})^q) ≤
    D^q*((∑ z ∈ C.pool m, (C.mass P m z)^q)*(∑ w ∈ C.pool n, (C.mass P n w)^q))
  rw [sum_product,sum_mul,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun w _ => ?_
  simp only [Prod.mk.injEq]
  refine (rpow_le_rpow measureReal_nonneg (hd n z w) (zero_le_one.trans h.le)).trans_eq ?_
  rw [Real.mul_rpow hD.le (mul_nonneg (show 0 ≤ C.mass P m z from measureReal_nonneg) (show 0 ≤ C.mass P n w from measureReal_nonneg)),
    Real.mul_rpow (show 0 ≤ C.mass P m z from measureReal_nonneg)
      (show 0 ≤ C.mass P n w from measureReal_nonneg)]

lemma Z_bound (hT : Measurable T) (h : 1 < q)
    (hD : 0 < D) (hd : C.Decoupled P m D) (hK : 0 < K) (hk : C.Boundary m K)
    (n : ℕ) :
    C.Z P q (m+n) ≤ K^(q-1)*(D^q*(C.Z P q m*C.Z P q n)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (C.Z_join hT h hD hd n)
    (rpow_nonneg hK.le _))
  refine Table.few_energy _ (C.table (m+n)) P
    (f := fun p : ℝ × ℝ => C.merge m p.1 p.2) (C.append m n) hK.le ?_ h
  intro z _
  obtain ⟨L,hL,he⟩ := hk n z
  refine ⟨L.image (fun w => (w,Function.invFun (C.merge m w) z)),
    (Nat.cast_le.mpr card_image_le).trans hL,fun x hx => ?_⟩
  change C.read (m+n) x = z at hx
  refine mem_image.mpr ⟨_,he x hx,?_⟩
  change (C.read m x,Function.invFun (C.merge m (C.read m x)) z) =
    (C.read m x,C.read n (T^[m] x))
  rw [← hx,C.append,Function.leftInverse_invFun (C.cancel m _)]

lemma R_bound (hT : Measurable T) (h : 1 < q)
    (hD : 0 < D) (hd : C.Decoupled P m D) (hK : 0 < K) (hk : C.Boundary m K)
    (n : ℕ) :
    C.R P q m - log K - q*log D/(q-1) + C.R P q n ≤ C.R P q (m+n) := by
  have ht := log_le_log (C.zpos P q (m+n)) (C.Z_bound hT h hD hd hK hk n)
  have h1 := C.zpos P q m
  have h2 := C.zpos P q n
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul h1.ne' h2.ne',log_rpow hD,log_rpow hK] at ht
  unfold R
  have := sub_pos.mpr h
  field_simp
  linarith

lemma R_extend (ht : Measurable T) (P : Measure Ω) [IsProbabilityMeasure P]
    (h : 1 < q) (m n : ℕ) :
    C.R P q (m+n) ≤ C.R P q m + C.size*n := by
  let J := (C.table m).joint (C.after ht m n)
  have he : C.Z P q m ≤ (exp (C.size*n))^(q-1) * C.Z P q (m+n) := by
    have hj : J.energy P q ≤ C.Z P q (m+n) := by
      refine J.refine_energy (C.table (m+n)) P ?_ h
      intro x y hx
      obtain ⟨h1,h2⟩ := Prod.mk.inj (show (C.read m x,C.read n (T^[m] x)) =
        (C.read m y,C.read n (T^[m] y)) from hx)
      change C.read (m+n) x = C.read (m+n) y
      rw [C.append,C.append,h1,h2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity))
    refine J.few_energy (C.table m) P (f := Prod.fst) (fun _ => rfl) (exp_pos _).le ?_ h
    intro z _
    refine ⟨(C.pool n).image (Prod.mk z),(Nat.cast_le.mpr card_image_le).trans (C.count n),?_⟩
    intro x hx
    exact mem_image.mpr ⟨_,C.mem n (T^[m] x),Prod.ext hx.symm rfl⟩
  have hb := log_le_log (C.zpos P q m) he
  rw [log_mul (by positivity) (C.zpos P q (m+n)).ne',log_rpow (exp_pos _),log_exp] at hb
  unfold R
  have := sub_pos.mpr h
  field_simp
  linarith

end
end Astra.Stationary.Code
