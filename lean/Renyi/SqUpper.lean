import Renyi.SqFrame

/-! # Subexponential sampling with slack implies the entropy upper bound -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β U L q : ℝ} {k l : ℝ → ℝ} {Ω : Type} [Fintype Ω] {P : Law Ω}

lemma floor_span {x R : ℝ} (hr : 1 ≤ R) :
    |(⌊x⌋:ℝ) - (⌊x/R⌋:ℝ)*R| ≤ R := by
  have hR : 0 < R := by linarith
  have h1 := (le_div_iff₀ hR).mp (Int.floor_le (x/R))
  have h2 := (div_lt_iff₀ hR).mp (Int.lt_floor_add_one (x/R))
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x],by linarith [Int.floor_le x]⟩

lemma floor_range {n : ℕ} {x R : ℝ} (hr : 0 < R) (h : |x| ≤ ((n:ℝ)+1)*R) :
    |⌊x/R⌋| ≤ ((n+1:ℕ):ℤ) := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · apply Int.le_floor.mpr
    rw [le_div_iff₀ hr]
    push_cast
    linarith
  apply Int.floor_le_iff.mpr
  rw [div_lt_iff₀ hr]
  push_cast
  linarith

lemma floor_charge (hl : Gentle β l L) (hL : 0 ≤ L)
    (hkl : ∀ x, l x ≤ q * k x) (n : ℕ) (x : ℝ) :
    charge β l n (⌊x⌋:ℝ) ≤ q * charge β k n x + L := by
  have ht : charge β l n x ≤ q * charge β k n x := by
    unfold charge
    rw [mul_sum]
    exact sum_le_sum fun _ _ => hkl _
  have hh := (abs_le.mp (hl n x ⌊x⌋)).1
  have hx : |x - (⌊x⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  linarith only [ht,hh,mul_le_of_le_one_right hL hx]

lemma quantized_bound (hp : P.Full) (hb : 1 < β)
    (hl : Gentle β l L) (hL : 0 ≤ L) (hu : Local β l U) (hU : 0 < U)
    (hkl : ∀ x, l x ≤ q * k x) (n : ℕ) (Y : Ω → ℝ)
    (hy : ∀ x, |Y x| ≤ ((n:ℝ)+1)*β^n) :
    P.H (fun x => ⌊Y x⌋) ≤ log (2*(n:ℝ)+3) +
    (q * P.E (fun x => charge β k n (Y x)) + L + (log U + log (mass β l n))) := by
  let c := fun x => ⌊Y x / β^n⌋
  let d := fun x => ⌊Y x⌋
  have h0 : 0 < β := by linarith
  have hR : 1 ≤ β^n := one_le_pow₀ hb.le
  have h1 := P.H_width hp c (n+1) (fun x => floor_range (by positivity) (hy x))
  rw [Nat.cast_add,Nat.cast_one,show 2*((n:ℝ)+1)+1=2*n+3 by ring] at h1
  refine (P.H_split hp c d).trans (add_le_add h1 ?_)
  have hs (x : Ω) : ∑ t ∈ branch c d x, score β l n t ≤ U * mass β l n := by
    apply hu n ((c x:ℝ)*β^n)
    intro t ht
    obtain ⟨y,he,rfl⟩ := in_branch.mp ht
    rw [← he]
    exact floor_span hR
  have hm := mass_pos h0 l n
  have h2 := P.conditional_cross hp c d (fun t : ℤ => score β l n t)
    (fun _ => exp_pos _) (mul_pos hU hm) hs
  simp only [log_mul hU.ne' hm.ne',score_log,neg_neg] at h2
  apply h2.trans
  rw [← P.mul,← P.const L,← P.add]
  exact add_le_add (P.mono fun x => floor_charge hl hL hkl n (Y x)) le_rfl

lemma log_affine {η : ℝ} (he : 0 < η) (n : ℕ) :
    log (2*(n:ℝ)+3) ≤ η*n + (3*η/2-log (η/2)) := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < η/2 * (2*(n:ℝ)+3))
  rw [log_mul (by positivity) (by positivity)] at h
  linarith only [h]

theorem upper_of_subexp (hb : 1 < β) (hl : Gentle β l L) (hL : 0 ≤ L)
    (hu : Local β l U) (hU : 0 < U) (hkl : ∀ x, l x ≤ q * k x)
    (hs : Subexp β l) : Upper β k q := by
  intro w hw _ η hη
  have he : 0 < η/2 := by positivity
  obtain ⟨J,hJ⟩ := hs _ he
  refine ⟨3*(η/2)/2-log ((η/2)/2) + L + log U + J +
    log (2*(⌈1/w⌉₊:ℝ)+3),?_⟩
  intro n Ω _ P hp Y hy
  linarith only [P.H_quantize hp Y hw,quantized_bound hp hb hl hL hu hU hkl n Y hy,
    log_affine he n,hJ n]

end
end Astra.Square
#print axioms Astra.Square.upper_of_subexp
