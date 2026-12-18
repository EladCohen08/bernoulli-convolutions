import Renyi.RVPower
import Renyi.MReweight

/-! # Entropy under a signed contraction from a list of possible first digits -/
open Finset Real
open scoped Classical
namespace Astra.Scenery
open Square Orders Multifractal
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (Alphabet Word val law)
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l β a b K : ℝ} {m n : ℕ}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma take_first (A : Alphabet α) (l : ℝ) (x : Word α (n+1)) :
    val A (n+1) l x = A.d (x 0) + l*val A n l (fun i => x i.succ) := by
  rw [Many.val,Fin.sum_univ_succ,Many.val,mul_sum]
  simp only [Many.term,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,pow_succ',mul_assoc]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma recover (hl : l ≠ 0) (hK : 0 < K)
    (h : Many.ListBound A l (val A 1 l) K) (n : ℕ) (z : ℝ) :
    ∃ S : Finset (Fin n → ℝ), (S.card:ℝ) ≤ K^n ∧ ∀ x : Word α n,
      val A n l x = z → (fun i => A.d (x i)) ∈ S := by
  induction n generalizing z with
  | zero => exact ⟨{fun _ => 0},by simp,fun _ _ => mem_singleton.mpr (Subsingleton.elim _ _)⟩
  | succ n ih =>
    obtain ⟨L,hL,hh⟩ := h n z
    choose S hs hv using ih
    let T (u : ℝ) := (S ((z-u)/l)).image (fun w => (Fin.cons u w : Fin (n+1) → ℝ))
    refine ⟨L.biUnion T,?_,fun x hx => ?_⟩
    · apply le_trans (Nat.cast_le.mpr card_biUnion_le)
      rw [Nat.cast_sum,pow_succ']
      apply (sum_le_card_nsmul L _ (K^n) (fun i _ =>
        (Nat.cast_le.mpr card_image_le).trans (hs _))).trans
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hL (by positivity)
    rw [take_first] at hx
    have hm := hh (fun _ => x 0) (fun i => x i.succ) (by simpa [Many.val,Many.term] using hx)
    simp only [Many.val,Many.term,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_mul] at hm
    refine mem_biUnion.mpr ⟨_,hm,mem_image.mpr ⟨_,hv _ (fun i => x i.succ) ?_,?_⟩⟩
    · exact (eq_div_iff hl).mpr (by linarith only [hx])
    funext i
    cases i using Fin.cases <;> simp

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma recover_rate (hl : l ≠ 0) (hK : 0 < K)
    (h : Many.ListBound A l (val A 1 l) K) :
    (single A).H A.d - log K ≤ Many.rate A l := by
  apply ge_of_tendsto (Many.entropy_limit A l)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let Y := fun x : Word α n => fun i => A.d (x i)
  have hp := Free.full_word A n
  have hb := (wordLaw A n).CI_card hp (val A n l) Y (pow_pos hK n) (by
    intro x
    obtain ⟨L,hL,hh⟩ := recover hl hK h n (val A n l x)
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans hL
    intro v hv
    obtain ⟨y,hy,rfl⟩ := in_branch.mp hv
    exact hh y hy)
  have ht := ((wordLaw A n).H_split hp (val A n l) Y).trans (add_le_add le_rfl hb)
  have he : (wordLaw A n).H Y = n * (single A).H A.d := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using!
      (single A).joint_entropy A.pos (fun _ : Fin n => A.d)
  rw [he,log_pow] at ht
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  change _ ≤ (wordLaw A n).H (val A n l)
  linarith only [ht]

lemma signed_rate_block (C : Grouping A l m) {R : Law (Word α m)} (hr : R.Full)
    (hl : l ≠ 0) (hK : 0 < K) (hk : Many.ListBound A l (val A m l) K) :
    R.H (val A m l) - log K ≤ Many.rate (Low.reweight C hr) (l^m) := by
  have h := recover_rate (pow_ne_zero m hl) hK (Stationary.reweight_list C hr hk)
  have he : R.H (val A m l) = R.H C.A.d := by
    apply R.H_eq hr <;> intro x y
    · rw [C.digits,C.digits,add_right_inj,mul_right_inj' C.pos.ne']
      exact id
    rw [C.digits,C.digits,add_right_inj,mul_right_inj' C.pos.ne']
    exact id
  rw [he]
  exact h

end
end Astra.Scenery
