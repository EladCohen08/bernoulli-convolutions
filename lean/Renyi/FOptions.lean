import Renyi.FCover

/-! # Cost of choosing a schedule or a common mask -/
open Finset Real
open scoped Classical
namespace Astra.Free
open Square Orders
noncomputable section

def masks (M N J : ℕ) (ζ : ℝ) :=
  (range (N*M+J)).powerset.filter fun s => (s.card:ℝ) ≤ ζ*N*M

variable {M N J r K : ℕ} {ζ u g γ θ : ℝ}

lemma mask_size (hu : 0 ≤ u) (hj : J ≤ N*M)
    (he : 16*exp (-u) ≤ g) (hz : 8*u*ζ ≤ g) :
    ((masks M N J ζ).card:ℝ) ≤ exp (g/4*M*N) := by
  let L := N*M+J
  have ha : (∑ s ∈ masks M N J ζ, exp (-(u*(ζ*N*M)))) ≤
      ∑ t ∈ (range L).powerset, ∏ _i ∈ t, exp (-u) := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => by positivity))
    intro t ht
    rw [prod_const,← Real.exp_nat_mul,exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left (mem_filter.mp ht).2 hu
    linarith
  rw [sum_const,nsmul_eq_mul,← prod_one_add,prod_const,card_range] at ha
  have hh : (1 + exp (-u))^L ≤ exp (L*exp (-u)) := by
    rw [exp_nat_mul,add_comm]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  rw [mul_comm,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  have hJ : (L:ℝ) ≤ 2*N*M := by
    have h : L ≤ 2*N*M := by unfold L; rw [mul_assoc,two_mul]; omega
    exact_mod_cast h
  have ht : 0 ≤ (N:ℝ)*M := by positivity
  linarith only [mul_le_mul_of_nonneg_right hJ (exp_pos (-u)).le,
    mul_le_mul_of_nonneg_right he ht,mul_le_mul_of_nonneg_right hz ht]

abbrev Choices (r K N : ℕ) := (Fin N → Fin (r+1)) × (Bool × Fin K)

lemma choices_size (hN : 0 < N) (hk : 0 < K)
    (hs : log (r+1:ℝ)+log (2*K:ℝ) ≤ g*θ/2*M) :
    (Fintype.card (Choices r K N):ℝ) ≤ exp (g*θ/2*M*N) := by
  simp only [Choices,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_fun,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow]
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h2 : 1 ≤ 2*(K:ℝ) := by exact_mod_cast (show 1 ≤ 2*K by omega)
  linarith only [le_mul_of_one_le_left (log_nonneg h2) h1,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) N)]

variable {Ω I D : Type} [Fintype Ω] {P : Law Ω} {q a z y b : ℝ} {c : Ω → ℤ}

def mix (s : Finset I) (z : ℝ) (F : I → Ω → ℝ) (x : Ω) :=
  ∑ i ∈ s, exp (-z)*F i x

omit [Fintype Ω] in
lemma mix_nn {s : Finset I} {F : I → Ω → ℝ} (hf : ∀ i x, 0 ≤ F i x) (x) :
    0 ≤ mix s z F x := sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (hf i x)

omit [Fintype Ω] in
lemma mix_ge {s : Finset I} {F : I → Ω → ℝ} (hf : ∀ i x, 0 ≤ F i x) {x}
    (h : ∃ i ∈ s, exp z ≤ F i x) : 1 ≤ mix s z F x := by
  obtain ⟨i,hi,h⟩ := h
  refine le_trans ?_ (single_le_sum (f := fun i => exp (-z)*F i x)
    (fun i _ => mul_nonneg (exp_pos _).le (hf i x)) hi)
  rw [exp_neg,inv_mul_eq_div]
  exact (one_le_div (exp_pos _)).mpr h

lemma mix_budget (hq : 1 < q) (ha : 0 ≤ a)
    {s : Finset I} {F : I → Ω → ℝ} (hf : ∀ i x, 0 ≤ F i x)
    (h : ∀ i, Budget q (batch P c (F i)) a) (hs : (s.card:ℝ) ≤ exp (z-b)) :
    Budget q (batch P c (mix s z F)) (exp (-b)^q*a) := by
  have he : batch P c (mix s z F) = fun v => ∑ i ∈ s, exp (-z)*batch P c (F i) v := by
    ext v
    simp only [batch,mix,sum_mul,mul_assoc,P.sumE,P.mul]
  rw [he]
  refine (blend (s := s) (w := fun _ => exp (-z)) hq.le
    (fun _ _ => (exp_pos _).le) (fun i _ => batch_nn P c (hf i)) (fun i _ => h i)).weaken ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ha
  apply rpow_le_rpow (by positivity) _ (by linarith)
  exact (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans_eq (by
    rw [← exp_add]; congr 1; ring)

lemma options (hq : 1 < q) (ha : 0 ≤ a)
    {s : Finset I} {t : Finset D} {F : I → Ω → ℝ} {G : D → Ω → ℝ}
    (hf : ∀ i x, 0 ≤ F i x) (hg : ∀ i x, 0 ≤ G i x)
    (h1 : ∀ i, Budget q (batch P c (F i)) a) (hs : (s.card:ℝ) ≤ exp (z-b))
    (h2 : ∀ i, Budget q (batch P c (G i)) a) (ht : (t.card:ℝ) ≤ exp (y-b))
    (hc : ∀ x, (∃ i ∈ s, exp z ≤ F i x) ∨ (∃ i ∈ t, exp y ≤ G i x)) :
    en P c q ≤ 2^q * (exp (-b)^q*a) := by
  have h := (mix_budget hq ha hf h1 hs).plus (mix_budget hq ha hg h2 ht)
    hq (batch_nn _ _ (mix_nn hf)) (batch_nn _ _ (mix_nn hg))
  suffices Budget q (hist P c) (2^q * (exp (-b)^q*a)) from this _
  apply h.mono (by linarith) (hist_nn P c)
  intro i
  rw [hist,Law.pr,batch,batch,← P.add]
  apply P.mono
  intro x
  rw [← add_mul]
  apply le_mul_of_one_le_left (flag_nonneg _)
  rcases hc x with h|h
  · exact (mix_ge hf h).trans (le_add_of_nonneg_right (mix_nn hg _))
  exact (mix_ge hg h).trans (le_add_of_nonneg_left (mix_nn hf _))

end
end Astra.Free
