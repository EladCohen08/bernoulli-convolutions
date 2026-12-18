import Renyi.LTilt

/-! # A finite dual formula with an entropy ceiling

Multipliers t between q and 1 cover both endpoints. In particular, t = 0
is permitted at order zero. -/
open Real Finset
open scoped Classical
namespace Astra.Low
open Square Orders
noncomputable section

variable {Ω I : Type} [Fintype Ω] {P R : Law Ω} {q t : ℝ}

def score (R P : Law Ω) (c : Ω → I) (q T : ℝ) :=
  (1-q)*min T (R.H c) - q*cost R P

def dual (P : Law Ω) (c : Ω → I) (q T t : ℝ) :=
  (1-t)*T + t*log (en P c (q/t))

lemma split_cap {s x T : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs : s ≤ 1) :
    (1-t*s)*min T x ≤ (1-t)*T + t*((1-s)*x) := by
  have h1 := mul_le_mul_of_nonneg_left (min_le_left T x) (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right T x) (mul_nonneg ht (sub_nonneg.mpr hs))
  linarith only [h1,h2]

lemma score_le_dual (hp : P.Full) (hr : R.Full) (c : Ω → I) (T : ℝ)
    (hq : 0 ≤ q) (h : t ∈ Set.Icc q 1) : score R P c q T ≤ dual P c q T t := by
  have ht := hq.trans h.1
  obtain ht0|ht0 := ht.eq_or_lt
  · have hq0 : q = 0 := le_antisymm (h.1.trans ht0.ge) hq
    simp only [score,dual,← ht0,hq0,sub_zero,zero_mul,one_mul,add_zero,min_le_left]
  let s := q/t
  have hs := (div_le_one ht0).mpr h.1
  have he : t*s = q := mul_div_cancel₀ q ht0.ne'
  have h1 := mul_le_mul_of_nonneg_left (variational hr hp c (div_nonneg hq ht)) ht
  have h2 := split_cap (x := R.H c) (T := T) ht h.2 hs
  rw [mul_div_cancel₀ _ ht0.ne'] at h2
  rw [mul_sub t,← mul_assoc t (q/t),he] at h1
  unfold score dual
  linarith only [h1,h2]

lemma optimize (hp : P.Full) (c : Ω → I) (T : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ (R : Law Ω) (t : ℝ), R.Full ∧ t ∈ Set.Icc q 1 ∧ score R P c q T = dual P c q T t := by
  by_cases h : (tilt hp c q).H c ≤ T
  · refine ⟨tilt hp c q,1,tilt_full hp c _,⟨hq',le_rfl⟩,?_⟩
    simp only [score,dual,min_eq_right h,sub_self,div_one,zero_mul,zero_add,one_mul,tilt_eq]
  by_cases hz : q = 0
  · refine ⟨tilt hp c q,0,tilt_full hp c _,⟨hz.le,zero_le_one⟩,?_⟩
    rw [score,dual,min_eq_left (le_of_not_ge h),hz]
    ring
  have hqp := lt_of_le_of_ne hq (Ne.symm hz)
  have hsat {s : ℝ} (hs : s ∈ Set.Icc q 1)
      (he : T ≤ (tilt hp c s).H c) (he' : s = 1 ∨ (tilt hp c s).H c = T) :
      ∃ (R : Law Ω) (t : ℝ), R.Full ∧ t ∈ Set.Icc q 1 ∧
        score R P c q T = dual P c q T t := by
    have hsp := hqp.trans_le hs.1
    refine ⟨tilt hp c s,q/s,tilt_full hp c _,
      ⟨(le_div_iff₀ hsp).mpr (mul_le_of_le_one_right hq hs.2),(div_le_one hsp).mpr hs.1⟩,?_⟩
    rw [score,min_eq_left he,dual,div_div_cancel₀ hz,← tilt_eq hp c s]
    rcases he' with hs1|hT
    · rw [hs1]; ring
    rw [hT]
    field_simp
    ring
  by_cases ht : T ≤ (tilt hp c 1).H c
  · exact hsat ⟨hq',le_rfl⟩ ht (Or.inl rfl)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hq' (continuous_H hp c).continuousOn
    (show T ∈ Set.Icc ((tilt hp c 1).H c) ((tilt hp c q).H c) from
      ⟨le_of_not_ge ht,le_of_not_ge h⟩)
  exact hsat hs he.ge (Or.inr he)

def optimum (P : Law Ω) (c : Ω → I) (q T : ℝ) :=
  ⨅ t : Set.Icc q 1, dual P c q T t

lemma score_le (hp : P.Full) (hr : R.Full) (c : Ω → I) (T : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : score R P c q T ≤ optimum P c q T := by
  have : Nonempty (Set.Icc q 1) := ⟨⟨1,hq',le_rfl⟩⟩
  exact le_ciInf fun t => score_le_dual hp hr c T hq t.property

lemma optimum_le (hp : P.Full) (c : Ω → I) (T : ℝ) (hq : 0 ≤ q)
    (h : t ∈ Set.Icc q 1) : optimum P c q T ≤ dual P c q T t := by
  refine ciInf_le (f := fun u : Set.Icc q 1 => dual P c q T u) ⟨score P P c q T,?_⟩ ⟨t,h⟩
  rintro _ ⟨s,rfl⟩
  exact score_le_dual hp hp c T hq s.property

theorem attained (hp : P.Full) (c : Ω → I) (T : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ R : Law Ω, R.Full ∧ optimum P c q T = score R P c q T := by
  obtain ⟨R,t,hr,ht,he⟩ := optimize hp c T hq hq'
  exact ⟨R,hr,le_antisymm ((optimum_le hp c T hq ht).trans_eq he.symm)
    (score_le hp hr c T hq hq')⟩

end
end Astra.Low
#print axioms Astra.Low.attained
