import Renyi.SqTotals

/-! # From the smooth potential to an atom bound for sums of independent samples -/
open Real Finset Filter
open scoped Classical
namespace Astra.Square
noncomputable section

variable {β ε d t U K γ C : ℝ} {k : ℝ → ℝ} {l a n H : ℕ}

def totalIndex (β : ℝ) (N m : ℕ) (x : Fin m → Points β N) : ℤ := ∑ i, (x i).val

lemma watch_atom (hb : 0 < β) (k : ℝ → ℝ) {m : ℕ} (hm : (m:ℝ) = t^2) (ht : 0 < t)
    {c : ℕ → Points β (l*n) → ℤ} (hc : Tiles (β^l) (unitX β (l*n)) c) (z : ℤ)
    (x : Fin m → Points β (l*n)) :
    flag (totalIndex β (l*n) m x = z) ≤ (1+2*t)^2 *
      (sample hb k (l*n)).watch (β^l) t (z/β^(l*n)) (unitX β (l*n)) c n x := by
  let P := sample hb k (l*n)
  let Y := unitX β (l*n)
  by_cases h : totalIndex β (l*n) m x = z
  · rw [flag_true h,Law.watch,pot_one,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    have hh (i : Fin m) : |P.forecast (β^l) Y c n (x i) - ((x i).val:ℝ)| ≤ 2 := by
      have he := P.forecast_near (sample_full _ _ _) hc n (x := x i) (y := x i) rfl
      rw [← pow_mul,coord_eq hb] at he
      exact he
    have he : ∑ i, ((x i).val:ℝ) = (z:ℝ) := by exact_mod_cast h
    have hv := (abs_sum_le_sum_abs (s := univ) _).trans
      (sum_le_sum (s := univ) fun i _ => hh i)
    rw [sum_sub_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hm] at hv
    have ho : |P.off (β^l) t (z/β^(l*n)) Y c n x| ≤ 2*t := by
      rw [Law.off,← pow_mul,mul_div_cancel₀ _ (by positivity),abs_div,abs_of_pos ht,
        div_le_iff₀ ht]
      linarith only [hv]
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ho) 2
  rw [flag_false h]
  exact mul_nonneg (sq_nonneg _) (pot_pos one_pos _).le

private lemma first_exp (hH : 0 < H)
    (he : log 82240 + 6*log β ≤ ε*H) (ha : 0 < a) (n : ℕ) :
    2*log (β^(H*a))*((n:ℝ)/H) + lossRate (β^(H*a)) (β^a)*n ≤
      (ε-log β) * ↑(H*a*n) := by
  have hh : (0:ℝ) < H := by positivity
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : 0 ≤ log 82240 := log_nonneg (by norm_num)
  unfold lossRate
  rw [log_pow,log_pow]
  push_cast
  have ht : 2*((H:ℝ)*a*log β)*(n/H) = 2*a*log β*n := by field_simp
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (a:ℝ)*n),
    mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ log 82240*(n:ℝ))]

private lemma second_exp (hH : 0 < H) (hε : 0 < ε)
    (hd : log β*H ≤ d/(2*H)*t^2) (a n : ℕ) (C : ℝ) :
    (d/(2*H)*a*n+C - d*a*(n/H))*t^2 ≤ (ε-log β) * ↑(H*a*n)+C*t^2 := by
  have hh : (0:ℝ) < H := by positivity
  have he : d*a*(n/H) = 2*(d/(2*H))*a*n := by field_simp
  rw [he]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (a:ℝ)*n),
    show 0 ≤ ε*H*a*n by positivity]

def Flat (β : ℝ) (h0 : 0 < β) (k : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ l m : ℕ, 0 < l ∧ 0 < m ∧ Even m ∧ ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ, ∀ z : ℤ,
      ((sample h0 k (l*n)).iid (Fin m)).pr (fun x => totalIndex β (l*n) m x = z)
        ≤ A * exp ((ε-log β)*↑(l*n))

lemma atom_bound (h : Regular β k U K) {m : ℕ} (hm : (m:ℝ) = t^2)
    (ht : 2*β^(H*a) ≤ t) (hB : 2 ≤ β^(H*a)) (hε : 0 < ε) (hd0 : 0 < d)
    (hH : 0 < H) (he : log 82240+6*log β ≤ ε*H) (ha : 0 < a)
    (hd : log β*H ≤ d/(2*H)*t^2)
    (hc : ∀ c : ℕ → Points β (H*a*n) → ℤ, Tiles (β^(H*a)) (unitX β (H*a*n)) c →
      let P := sample h.pos_base k (H*a*n)
      P.E (fun x => exp (d*a*defect P (β^(H*a)) (β^a) (unitX β (H*a*n)) c n x)) ≤
        exp (d/(2*H)*a*n+C)) (z : ℤ) :
    ((sample h.pos_base k (H*a*n)).iid (Fin m)).pr
        (fun x => totalIndex β (H*a*n) m x = z) ≤
      ((1+2*t)^2 * (1+exp (C*t^2))) * exp ((ε-log β)*↑(H*a*n)) := by
  let P := sample h.pos_base k (H*a*n)
  obtain ⟨c,hc'⟩ := tiles_exist hB (unitX β (H*a*n))
  have hp := sample_full h.pos_base k (H*a*n)
  have ht' : 0 < t := by linarith
  have hm' : (Fintype.card (Fin m):ℝ) = t^2 := by simpa using hm
  have h1 := P.watch_split hp (by linarith : 1 ≤ β^(H*a)) (one_le_pow₀ h.base.le)
    hc' hm' ht (z/β^(H*a*n)) n (by positivity) (hc c hc') ((n:ℝ)/H)
  refine (Law.mono _ (watch_atom h.pos_base k hm ht' hc' z)).trans ?_
  rw [Law.mul,mul_assoc ((1+2*t)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply h1.trans
  rw [add_mul (1:ℝ),one_mul,← exp_add,add_comm (C*t^2)]
  exact add_le_add (exp_le_exp.mpr (first_exp hH he ha _))
    (exp_le_exp.mpr (second_exp hH hε hd _ _ _))


theorem flat_of_growth (h : Regular β k U K) (hγ : 0 < γ) (hg : Growth β k γ) :
    Flat β h.pos_base k := by
  intro ε hε
  let d := min (γ/2) (log β)
  have hd : 0 < d := lt_min (by positivity) (log_pos h.base)
  obtain ⟨H,hH⟩ := exists_nat_gt (max 1 ((log 82240+6*log β)/ε))
  have hH' := (max_lt_iff.mp hH).1
  have hp : 0 < H := by exact_mod_cast (zero_lt_one.trans hH')
  have he : log 82240+6*log β ≤ ε*H := by
    linarith [(div_lt_iff₀ hε).mp (max_lt_iff.mp hH).2]
  let τ := d / (2*H)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨C,hC⟩ := few_poor h hg hd (by unfold d; linarith [min_le_left (γ/2) (log β)])
    (min_le_right _ _) hp hτ
  have hG : ∀ᶠ a : ℕ in atTop, 2 ≤ β^(H*a) := by
    simp_rw [pow_mul]
    exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ h.base hp.ne')).eventually
      (eventually_ge_atTop 2)
  obtain ⟨a,ha,hB,hc⟩ := ((eventually_gt_atTop 0).and (hG.and hC)).exists
  obtain ⟨v,hv⟩ := exists_nat_gt (max (2*β^(H*a)) (log β*H/τ))
  let t := 2*v
  have ht : max (2*β^(H*a)) (log β*H/τ) < t := hv.trans_le (by
    exact_mod_cast (by unfold t; omega : v ≤ t))
  obtain ⟨ht1,ht2⟩ := max_lt_iff.mp ht
  have ht3 : (1:ℝ) < t := by linarith
  have ht0 : 0 < t := by exact_mod_cast (zero_lt_one.trans ht3)
  have h4 : log β*H ≤ τ*t^2 := by
    have h5 : (t:ℝ) ≤ t^2 := by nlinarith
    exact ((div_lt_iff₀ hτ).mp ht2).le.trans (by rw [mul_comm]; gcongr)
  refine ⟨H*a,t^2,by positivity,by positivity,by unfold t; simp [sq],(1+2*(t:ℝ))^2 * (1+exp (C*(t:ℝ)^2)),
    by positivity,fun n => ?_⟩
  exact atom_bound h (by push_cast; rfl) ht1.le hB hε hd hp he ha h4 (hc n)

end
end Astra.Square
#print axioms Astra.Square.flat_of_growth
