import Renyi.SqTranslate

/-! # From fine paired collisions or exact collision entropy to energy

The separation hypothesis below distinguishes only different values.
It may hold on an arbitrarily sparse subsequence of lengths.
-/
open Real Finset Filter Polynomial
open scoped Classical
namespace Astra.Square
open Many (Alphabet Word)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {β C η : ℝ} {Q R n : ℕ} {F : ℤ[X]}

def FinePairs (β : ℝ) :=
  ∃ C η : ℝ, 0 < η ∧ ∃ᶠ n : ℕ in atTop,
    collision A β⁻¹ n (exp (-(C*n))) ≤ exp (-((log β + η)*n))

def OftenSeparated (l : ℝ) :=
  ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, ∀ x y : Word α n, Many.val A n l x ≠ Many.val A n l y →
    exp (-(C*n)) ≤ |Many.val A n l x-Many.val A n l y|

lemma often (l : ℝ) (h : Many.Separated A l) : OftenSeparated A l := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,(Eventually.of_forall fun n => by simpa only [neg_mul] using hC n).frequently⟩

lemma exact_rate (l : ℝ) (n : ℕ) :
    collision A l n 0 ≤ exp (-(Renyi.h A l 2*n)) := by
  rw [exact_collision,← log_le_iff_le_exp (Renyi.z_pos A l 2 n)]
  have h := Renyi.rate_le_block A l (by norm_num : (1:ℝ)<2) n
  unfold Renyi.H at h
  norm_num at h
  linarith

lemma fine_of_gap (hs : OftenSeparated A β⁻¹) (hh : log β < Renyi.h A β⁻¹ 2) :
    FinePairs A β := by
  obtain ⟨C,hC⟩ := hs
  refine ⟨C+1,Renyi.h A β⁻¹ 2 - log β,sub_pos.mpr hh,?_⟩
  refine (hC.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro n ⟨hn,hn'⟩
  rw [add_sub_cancel]
  refine le_trans ?_ (exact_rate A β⁻¹ n)
  apply Law.mono
  intro x
  apply flag_mono
  intro h
  by_cases he : Many.val A n β⁻¹ x.1 = Many.val A n β⁻¹ x.2
  · simp [difVal,he]
  have h1 : exp (-((C+1)*n)) < exp (-(C*n)) :=
    exp_lt_exp.mpr (by linarith [Nat.cast_pos (α := ℝ) |>.mpr hn'])
  exact False.elim ((hn x.1 x.2 he).not_gt (h.trans_lt h1))

private lemma radius_eventual (hb : 1 < β) (hQ : 0 < Q) (C : ℝ) :
    ∃ R : ℕ, ∀ᶠ n : ℕ in atTop, 1/8 ≤ β^(n+R*n)*angle Q * exp (-(C*n)) := by
  have h0 : 0 < β := by linarith
  have h1 := log_pos hb
  have h2 := angle_pos hQ
  obtain ⟨R,hR⟩ := exists_nat_gt (C / log β)
  have h3 : C < R * log β := (div_lt_iff₀ h1).mp hR
  refine ⟨R,?_⟩
  filter_upwards [eventually_slope h1 (log (1/8) - log (angle Q))] with n hn
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) h2.ne',log_pow,log_exp]
  push_cast
  linarith only [hn,mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg n)]

lemma scaled_fine (h0 : 0 < β) (hQ : 0 < Q)
    (hr : 1/8 ≤ β^(n+R*n)*angle Q * exp (-(C*n))) (z : ℝ) :
    smallPr ((twin A).iid (Fin n)) (series β (phase A Q) n) (β^(n+R*n)) z ≤
      3 * collision A β⁻¹ n (exp (-(C*n))) := by
  rw [smallPr,zip_pr A β Q n (fun d => β^(n+R*n) * |d-z| ≤ 1/8)]
  have h1 := angle_pos hQ
  refine le_trans ?_ ((wordLaw A n).translated (Many.val A n β⁻¹)
    (exp_pos (-(C*n))) (z/angle Q))
  apply Law.mono
  intro w
  apply flag_mono
  intro he
  apply le_of_mul_le_mul_left _ (show 0 < β^(n+R*n)*angle Q by positivity)
  apply le_trans _ hr
  rw [mul_assoc (β^_)]
  have e : angle Q * |difVal A β⁻¹ n w - z/angle Q| =
      |angle Q*difVal A β⁻¹ n w-z| := by
    nth_rw 1 [← abs_of_pos h1]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ h1.ne']
  exact (mul_le_mul_of_nonneg_left e.le (by positivity)).trans he

lemma surplus_of_fine (hb : 1 < β) (hq : Period β Q) (h : FinePairs A β) :
    Surplus A β Q := by
  obtain ⟨C,η,hη,hc⟩ := h
  obtain ⟨R,hR⟩ := radius_eventual hb hq.pos C
  have h0 : 0 < β := by linarith
  refine ⟨R,η/2,by positivity,(hc.and_eventually
    (hR.and (eventually_slope (half_pos hη) (log 3)))).mono ?_⟩
  rintro n ⟨hn,hr,ht⟩ z
  have h1 := (scaled_fine A h0 hq.pos hr z).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β^n)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity),log_exp,log_exp]
  linarith only [ht]

theorem energy_of_fine (hβ : Fourier.AlgBase β F) (hq : Period β Q) (hf : FinePairs A β) :
    EnergyBound A β Q := energy_of_surplus A hβ hq (surplus_of_fine A hβ.one_lt hq hf)

theorem energy_of_gap (hβ : Fourier.AlgBase β F) (hq : Period β Q)
    (hs : OftenSeparated A β⁻¹) (hh : log β < Renyi.h A β⁻¹ 2) :
    EnergyBound A β Q := energy_of_fine A hβ hq (fine_of_gap A hs hh)

end
end Astra.Square
#print axioms Astra.Square.energy_of_gap
