import Renyi.SqAmplify

/-! # Passing a collision surplus through a small deletion and amplifying it -/
open Real Finset Filter Polynomial
open scoped Classical
namespace Astra.Square
open Many (Alphabet)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) {β η u : ℝ} {Q R n : ℕ} {F : ℤ[X]}

/-- Fine-scale small probabilities for the *original* differences. -/
def Surplus (β : ℝ) (Q : ℕ) :=
  ∃ (R : ℕ) (η : ℝ), 0 < η ∧ ∃ᶠ n : ℕ in atTop,
    FineAt β n R η ((twin A).iid (Fin n)) (series β (phase A Q) n)

def EnergyBound (β : ℝ) (Q : ℕ) :=
  ∃ v : ℝ, 0 < v ∧ v < 1 ∧ SummableShells β (penalty A Q v)

lemma thin_choice (hη : 0 < η) : ∃ u : ℝ, ∃ hu : 0 < u, ∃ hu1 : u < 1,
    ∀ x, (thin A hu hu1.le).w x ≤ exp (η/2)*(twin A).w x := by
  let z := (A.left,A.left)
  let d := exp (η/2)-1
  have hd : 0 < d := sub_pos.mpr (by simpa only [exp_zero] using exp_lt_exp.mpr (by positivity : 0 < η/2))
  have hp : 0 < (twin A).w z := mul_pos (A.pos _) (A.pos _)
  let t := min (1/2) (d*(twin A).w z)
  have ht : 0 < t := lt_min (by norm_num) (mul_pos hd hp)
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have ht2 : t ≤ d*(twin A).w z := min_le_right _ _
  refine ⟨1-t,by linarith,by linarith,fun x => ?_⟩
  have h1 := mul_nonneg ht.le ((twin A).pos x)
  have h2 := mul_nonneg hd.le ((twin A).pos x)
  change (1-t)*(twin A).w x + (if x = z then 1-(1-t) else 0) ≤ _
  unfold d at ht2 h2
  split
  · subst x; linarith
  linarith

lemma thin_fine (h0 : 0 < β) (hu : 0 < u) (hu1 : u < 1)
    (ht : ∀ x, (thin A hu hu1.le).w x ≤ exp (η/2)*(twin A).w x)
    (h : FineAt β n R η ((twin A).iid (Fin n)) (series β (phase A Q) n)) :
    FineAt β n R (η/2) ((thin A hu hu1.le).iid (Fin n)) (series β (phase A Q) n) := by
  intro z
  have hh (x : Fin n → α × α) : ((thin A hu hu1.le).iid (Fin n)).w x ≤
      exp (n * (η/2)) * ((twin A).iid (Fin n)).w x := by
    rw [Law.iid_w,Law.iid_w,exp_nat_mul]
    refine (Finset.prod_le_prod₀ (s := univ) (fun i _ => (thin A hu hu1.le).pos (x i))
      (fun i _ => ht (x i))).trans_eq ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  let f := fun x => flag (β^(n+R*n) * |series β (phase A Q) n x-z| ≤ 1/8)
  have he : ((thin A hu hu1.le).iid (Fin n)).E f ≤
      exp (n * (η/2)) * ((twin A).iid (Fin n)).E f := by
    unfold Law.E
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hh x) (flag_nonneg _)
  refine (mul_le_mul_of_nonneg_left he (pow_pos h0 n).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (h z) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

theorem energy_of_surplus (hβ : Fourier.AlgBase β F) (hq : Period β Q)
    (hs : Surplus A β Q) : EnergyBound A β Q := by
  obtain ⟨R,η,hη,h⟩ := hs
  obtain ⟨u,hu,hu1,ht⟩ := thin_choice A hη
  obtain ⟨v,huv,hv⟩ := exists_between hu1
  refine ⟨v,hu.trans huv,hv,amplify_fine A hβ hq hu huv hv
    ⟨R,η/2,by positivity,?_⟩⟩
  exact h.mono fun n hn => ⟨_,_,_,_,penalty_realized A hβ.one_lt hq hu hu1 n,
    phase_series A hβ.one_lt hq n,thin_fine A hβ.α_pos hu hu1 ht hn⟩

lemma pairs_of_energy (hb : 1 < β) (h : EnergyBound A β Q) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, β^n * ((twin A).iid (Fin n)).pr
      (fun x => β^n*|series β (phase A Q) n x| ≤ 1) ≤ K := by
  obtain ⟨u,hu,hu1,K,hK,h,_⟩ := h
  exact ⟨2*K,by positivity,fun n => (true_pairs A hb Q hu hu1 n).trans
    (mul_le_mul_of_nonneg_left (h n) (by norm_num))⟩

end
end Astra.Square
#print axioms Astra.Square.energy_of_surplus
