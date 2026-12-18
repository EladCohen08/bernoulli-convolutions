import Renyi.FTrack

/-! # Young's inequality with a local normalization -/
open Finset Real
open scoped Classical
namespace Astra.Free
open Square Orders
open Many (Alphabet)
noncomputable section

variable {Ω α : Type} [Fintype Ω] [Fintype α] {P : Law Ω} {A : Alphabet α}
  {q η β g c D : ℝ} {M : ℕ} {F : Ω → ℝ} {V : Ω → ℤ}

lemma scaled (h : Young A β q η c M) (hq : 1 < q)
    (hf : ∀ x, 0 ≤ F x) (hu : P.E F ≤ D)
    (hw : ∀ x, 0 < P.w x * F x → |(V x:ℝ)| ≤ β^M/2)
    (ha : ∀ v, batch P V F v ≤ exp (-(2*η*M))*D)
    (hc : g*q ≤ c*M) (hd : g ≤ η*M) :
    Budget q (shade P F V (hist (wordLaw A M) (Orders.bin A β M)))
      (D^q * (coarse A β q M * exp (-(g*q)))) := by
  have hq0 : 0 < q := by linarith
  have hn := P.nonneg hf
  rcases (hn.trans hu).eq_or_lt with he|hD
  · subst D
    have he' := shade_budget P V hf (hist_nn _ _) hq
      (en_budget (wordLaw A M) (Orders.bin A β M) hq0)
    rw [le_antisymm hu hn,zero_rpow hq0.ne',zero_mul] at he'
    rw [zero_rpow hq0.ne',zero_mul]
    exact he'
  let U := fun x => F x/D
  have hu' : P.E U ≤ 1 := by
    unfold U; rw [P.div]; exact (div_le_one hD).mpr hu
  have hU (x) : 0 ≤ U x := div_nonneg (hf _) hD.le
  have hw' (x : Ω) (hx : 0 < P.w x * U x) : |(V x:ℝ)| ≤ β^M/2 := by
    apply hw
    unfold U at hx
    rw [← mul_div_assoc] at hx
    rwa [lt_div_iff₀ hD,zero_mul] at hx
  have ha' (v) : batch P V U v ≤ exp (-η*M)*exp (-(η*M)) := by
    have he : batch P V U v = batch P V F v / D := by
      simp only [batch,U,div_mul_eq_mul_div,P.div]
    rw [he,← exp_add,show -η*M + -(η*M) = -(2*η*M) by ring]
    exact (div_le_iff₀ hD).mpr (ha v)
  have hh := subprob h hq hU hu' hw' ha' hc
    (show g*q ≤ q*(η*M) by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd hq0.le)
  have hh' := hh.mul (shade_nn P V hU (hist_nn _ _)) hD.le
  refine hh'.mono hq0.le (shade_nn P V hf (hist_nn _ _)) ?_
  intro i
  unfold shade U
  rw [← P.mul]
  exact le_of_eq (P.cong fun x => by rw [← mul_assoc,mul_div_cancel₀ _ hD.ne'])

lemma reward (h : Young A β q η c M) (hq : 1 < q)
    (hf : ∀ x, 0 ≤ F x) (hu : P.E F ≤ D) (T : Ω → Prop)
    (hw : ∀ x, 0 < P.w x * F x → |(V x:ℝ)| ≤ β^M/2)
    (ha : ∀ v, batch P V (fun x => F x*flag (T x)) v ≤ exp (-(2*η*M))*D)
    (hc : g*q ≤ c*M) (hd : g ≤ η*M) :
    Budget q (shade P (fun x => F x * exp (g*flag (T x))) V
      (hist (wordLaw A M) (Orders.bin A β M))) (2^q*(D^q * coarse A β q M)) := by
  have hq0 : 0 < q := by linarith
  let u := hist (wordLaw A M) (Orders.bin A β M)
  have hn (i) : 0 ≤ u i := hist_nn ..
  have h1 : Budget q (shade P F V u) (D^q*coarse A β q M) :=
    (shade_budget P V hf hn hq (en_budget _ _ hq0)).weaken
      (mul_le_mul_of_nonneg_right (rpow_le_rpow (P.nonneg hf) hu hq0.le) (coarse_pos ..).le)
  let G := fun x => F x*flag (T x)
  have hG (x) : 0 ≤ G x := mul_nonneg (hf _) (flag_nonneg _)
  have hle (x) : G x ≤ F x := mul_le_of_le_one_right (hf x) (flag_one _)
  have h2 := scaled h hq hG ((P.mono hle).trans hu) (V := V)
    (fun x hx => hw x (hx.trans_le (mul_le_mul_of_nonneg_left (hle x) (P.pos _)))) ha hc hd
  have h3 := h2.mul (shade_nn P V hG hn) (exp_pos g).le
  rw [rpow_def_of_pos (exp_pos _),log_exp,mul_left_comm,mul_left_comm (exp (g*q)),
    ← exp_add,add_neg_cancel,exp_zero,mul_one] at h3
  refine (h1.plus h3 hq (shade_nn _ _ hf hn)
    (fun _ => mul_nonneg (exp_pos _).le (shade_nn _ _ hG hn _))).mono hq0.le
      (shade_nn _ _ (fun x => mul_nonneg (hf x) (exp_pos _).le) hn) ?_
  intro i
  unfold shade
  rw [← P.mul,← P.add]
  apply P.mono
  intro x
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Delay.bump g (T x)) (hf x)) (hn _)).trans_eq ?_
  unfold G
  ring

end
end Astra.Free
