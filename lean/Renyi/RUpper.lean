import Renyi.RRetain
import Renyi.VBound

/-! # Entropy upper bounds with the initial integer part retained -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

variable {β L q : ℝ} {k l : ℝ → ℝ} {Ω : Type} [Fintype Ω] {P : Law Ω}

def Vertical (β : ℝ) (k : ℝ → ℝ) (q : ℝ) :=
  ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ η : ℝ, 0 < η → ∃ J : ℝ,
    ∀ (n : ℕ) {Ω : Type} [Fintype Ω] (P : Law Ω), P.Full → ∀ Y : Ω → ℝ,
      P.H (fun x => ⌊Y x/w⌋) ≤ q*P.E (fun x => charge β k n (Y x)) + η*n + J +
        P.H (fun x => ⌊Y x/β^n⌋)

theorem vertical (hb : 1 < β) (hl : Gentle β l L) (hL : 0 ≤ L)
    (hkl : ∀ x, l x ≤ q*k x) (hs : Dyad.Translated β l) : Vertical β k q := by
  intro w hw _ η hη
  obtain ⟨C,hC,h⟩ := hs η hη
  refine ⟨L+log C+log (2*(⌈1/w⌉₊:ℝ)+3),?_⟩
  intro n Ω _ P hp Y
  let c := fun x => ⌊Y x / β^n⌋
  let d := fun x => ⌊Y x⌋
  have hR : 1 ≤ β^n := one_le_pow₀ hb.le
  have hz (x : Ω) : ∑ t ∈ branch c d x, score β l n t ≤ C * exp (η*n) := by
    apply h n ((c x:ℝ)*β^n)
    intro t ht
    obtain ⟨y,he,rfl⟩ := in_branch.mp ht
    rw [← he]
    exact floor_span hR
  have h2 := P.conditional_cross hp c d (fun t : ℤ => score β l n t)
    (fun _ => exp_pos _) (mul_pos hC (exp_pos _)) hz
  simp only [log_mul hC.ne' (exp_pos _).ne',log_exp,score_log,neg_neg] at h2
  have h3 : P.E (fun x => charge β l n (d x)) ≤ q*P.E (fun x => charge β k n (Y x)) + L := by
    rw [← P.mul,← P.const L,← P.add]
    exact P.mono fun x => floor_charge hl hL hkl n (Y x)
  have he := P.H_split hp c d
  unfold d c at *
  linarith only [h2,h3,he,P.H_quantize hp Y hw]

lemma sum_floor {m : ℕ} (hp : P.Full) (X : Ω → ℝ) :
    (P.iid (Fin m)).H (fun x => ⌊∑ i, X (x i)⌋) ≤ m * (first P X + 1) := by
  let c := fun (x : Fin m → Ω) (i : Fin m) => ⌊X (x i)⌋
  let d := fun (x : Fin m → Ω) => ⌊∑ i, X (x i)⌋
  let Q := P.iid (Fin m)
  have hi := P.iid_full (ι := Fin m) hp
  have hc : Q.H c = m * first P X := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Q,c,first] using
      P.joint_entropy hp (fun _ : Fin m => fun x => ⌊X x⌋)
  have hd : Q.CI c d ≤ log ((m:ℝ)+1) := by
    apply Q.CI_card hi _ _ (by positivity)
    intro x
    let z := ∑ i, c x i
    have hs : branch c d x ⊆ Icc z (z+m) := by
      intro j hj
      obtain ⟨y,hy,rfl⟩ := in_branch.mp hj
      have he : z = ∑ i, ⌊X (y i)⌋ := by unfold z; rw [← hy]
      unfold d
      rw [mem_Icc,he]
      constructor
      · apply Int.le_floor.mpr
        rw [Int.cast_sum]
        exact sum_le_sum fun i _ => Int.floor_le _
      apply Int.floor_le_iff.mpr
      have ht := sum_le_sum (s := univ) fun i _ => (Int.lt_floor_add_one (X (y i))).le
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
      push_cast
      linarith
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Int.card_Icc,show (z + (m:ℤ) + 1 - z).toNat = m+1 by omega]
    simp
  refine (Q.H_split hi c d).trans ?_
  rw [hc]
  linarith only [hd,log_le_sub_one_of_pos (by positivity : (0:ℝ) < m+1)]

lemma first_nonneg (hp : P.Full) (X : Ω → ℝ) : 0 ≤ first P X := by
  have hh := P.H_mono hp (c := fun _ => ()) (d := fun x => ⌊X x⌋) (fun _ _ _ => rfl)
  rw [P.H_const] at hh
  exact hh

end
end Astra.Translate
