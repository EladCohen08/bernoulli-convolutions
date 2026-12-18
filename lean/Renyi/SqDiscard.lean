import Renyi.SqToll

/-! # The expected cost of terminal events and close pairs of high severity -/
open Real Finset
open scoped Classical
namespace Astra.Square
noncomputable section

variable {B S n j i : ℕ} {M : ℝ}

/-- Deterministic dichotomy between a retained event, a short
remaining horizon, and a later high-severity occurrence. -/
lemma discard (hb : 4 ≤ B) (hs : 6 ≤ S) (hm : 0 < M) (hsm : 12 * M ≤ S)
    (s : ℕ → ℕ) (p : ℕ → ℝ) (hp : ∀ i, (rad B (s i) : ℝ)^16 ≤ p i) (hj : j < n) :
    2 * M * marked S (s j) ≤
    2 * M * (flag (j ∈ events B S n s) * s j + toll j n * p j) +
      ∑ i ∈ range n, if j < i then toll j i * (marked S (s j) * p i) else 0 := by
  have hn (i : ℕ) : 0 ≤ p i := le_trans (by positivity) (hp i)
  have hterm : 0 ≤ toll j n * p j := mul_nonneg (toll_nonneg _ _) (hn j)
  have hf : 0 ≤ flag (j ∈ events B S n s) * s j :=
    mul_nonneg (flag_nonneg _) (by positivity)
  have hb' (i : ℕ) (_ : i ∈ range n) :
      0 ≤ if j < i then toll j i * (marked S (s j) * p i) else 0 := by
    split
    · exact mul_nonneg (toll_nonneg _ _) (mul_nonneg (marked_nn _ _) (hn i))
    exact le_rfl
  have hh := sum_nonneg hb'
  by_cases hsj : S ≤ s j
  swap
  · conv_lhs => rw [marked,ite_eq_right hsj,mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg hf hterm)) hh
  have hmj : marked S (s j) = (s j:ℝ) := ite_eq_left hsj
  have hS : (S:ℝ) ≤ s j := by exact_mod_cast hsj
  have h6 : (6:ℝ) ≤ S := by exact_mod_cast hs
  by_cases hend : n ≤ j + rad B (s j)
  · have hpay := pay_toll hb hj.le hend (show s j ≤ 4*s j by omega)
      (hp j) (by linarith : (6:ℝ) * 1 ≤ s j)
    conv_lhs => rw [hmj]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by linarith only [hf,hpay])
      (by positivity)) hh
  by_cases hnested : ∀ i, Hit B s j i → 4*s i ≤ s j
  · have hmem : j ∈ events B S n s :=
      mem_filter.mpr ⟨mem_range.mpr hj,hsj,lt_of_not_ge hend,hnested⟩
    conv_lhs => rw [hmj]
    rw [flag_true hmem,one_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hterm) (by positivity)) hh
  push Not at hnested
  obtain ⟨i,hi,hi'⟩ := hnested
  have hlt : i ∈ range n := mem_range.mpr (hi.2.trans_lt (lt_of_not_ge hend))
  have hpay := pay_toll hb hi.1.le hi.2 hi'.le (hp i) (by linarith : 6 * (2*M) ≤ s j)
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (add_nonneg hf hterm))
  apply le_trans _ (single_le_sum hb' hlt)
  rw [ite_eq_left hi.1,hmj]
  have h1 : 2*M ≤ toll j i * p i := le_trans
    (le_mul_of_one_le_right (by positivity) (by linarith : (1:ℝ) ≤ s j)) hpay
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (s j) : (0:ℝ) ≤ s j)]

variable {Ω A : Type} [Fintype Ω] (P : Law Ω) (c : ℕ → Ω → A)

def price (x : Ω) (i : ℕ) := (P.chance (c i) (c (i+1)) x)⁻¹
def severity (B : ℕ) (x : Ω) (i : ℕ) := sev B (P.gain (c i) (c (i+1)) x)

variable {P c}

lemma severity_reads (h : Tree c M) (B : ℕ) (hij : j < i) :
    Reads (c i) (fun x => severity P c B x j) := by
  intro x y e
  dsimp only [severity,Law.gain]
  rw [P.chance_reads (h.nested j) x y (h.earlier hij x y e)]

lemma budget (h : Tree c M) (hP : P.Full) (hb : 4 ≤ B) (x : Ω) (i : ℕ) :
    (rad B (severity P c B x i) : ℝ)^16 ≤ price P c x i :=
  price_ge hb (P.chance_pos hP _ _ _) (P.chance_le hP (h.nested i) _)

lemma later (h : Tree c M) (hP : P.Full) (hm : 0 < M) (B S j n : ℕ) :
    P.E (fun x => ∑ i ∈ range n, if j < i then
      toll j i * (marked S (severity P c B x j) * price P c x i) else 0) ≤
    M * P.E (fun x => marked S (severity P c B x j)) := by
  let f := fun x => marked S (severity P c B x j)
  have hn (x : Ω) : 0 ≤ f x := marked_nn _ _
  have hp := mul_nonneg hm.le (P.nonneg hn)
  rw [P.sumE]
  refine (sum_le_sum (g := fun i => toll j i * (M * P.E f)) fun i _ => ?_).trans ?_
  · by_cases hi : j < i
    · simp only [hi,↓reduceIte]
      rw [P.mul]
      apply mul_le_mul_of_nonneg_left _ (toll_nonneg _ _)
      apply P.payment hP (h.nested i) (h.width i) _ hn
      exact fun x y he => congrArg (marked S) (severity_reads (P := P) h B hi x y he)
    simp only [hi,↓reduceIte,P.const]
    exact mul_nonneg (toll_nonneg _ _) hp
  rw [← sum_mul]
  exact mul_le_of_le_one_left hp (toll_row _ _)

lemma retain_step (h : Tree c M) (hP : P.Full) (hb : 4 ≤ B)
    (hs : 6 ≤ S) (hm : 0 < M) (hsm : 12 * M ≤ S) (hj : j < n) :
    P.E (fun x => marked S (severity P c B x j)) ≤
      2 * P.E (fun x => flag (j ∈ events B S n (severity P c B x)) * severity P c B x j) +
      2 * toll j n * M := by
  have h1 := P.mono (fun x => discard hb hs hm hsm (severity P c B x) (price P c x)
    (budget h hP hb x) hj)
  rw [P.mul,P.add,P.mul,P.add,P.mul] at h1
  have h2 := later h hP hm B S j n
  have h3 : P.E (fun x => price P c x j) ≤ M :=
    P.pay_const hP (h.nested j) (h.width j)
  apply le_of_mul_le_mul_left _ hm
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (mul_nonneg hm.le (toll_nonneg j n))]

theorem retain (h : Tree c M) (hP : P.Full) (hb : 4 ≤ B)
    (hs : 6 ≤ S) (hm : 0 < M) (hsm : 12 * M ≤ S) (n : ℕ) :
    P.E (fun x => ∑ j ∈ range n, marked S (severity P c B x j)) ≤
    2 * P.E (fun x => ∑ j ∈ events B S n (severity P c B x), (severity P c B x j:ℝ)) + 2*M := by
  have he (x : Ω) :
      (∑ j ∈ events B S n (severity P c B x), (severity P c B x j:ℝ)) =
      ∑ j ∈ range n, flag (j ∈ events B S n (severity P c B x)) * severity P c B x j := by
    have ht : (range n).filter (fun j => j ∈ events B S n (severity P c B x)) =
        events B S n (severity P c B x) := by
      ext j
      exact mem_filter.trans (and_iff_right_of_imp fun hj => mem_range.mpr (event_mem hj).1)
    rw [← ht]
    rw [sum_filter]
    simp only [flag,mem_filter,ite_mul,one_mul,zero_mul]
    exact sum_congr rfl fun j hj => by simp [hj]
  simp_rw [he]
  rw [P.sumE,P.sumE]
  have ht := sum_le_sum (s := range n) fun _ hj => retain_step h hP hb hs hm hsm (mem_range.mp hj)
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum] at ht
  exact ht.trans (by gcongr; linarith only [toll_col n n])

end
end Astra.Square
