import Renyi.SqLedger

/-! # Every close match earns a large score in at least one delay class -/
open Real Finset
open scoped Classical
namespace Astra.Square.Delay
noncomputable section

variable {Ω : Type} [Fintype Ω] {P : Law Ω} {B r g C : ℝ} {X : Ω → ℝ}
    {J : Finset ℕ} {K H : ℕ}

lemma total_credit (hg : 0 ≤ g)
    (he : ∀ y, ∃ d ∈ J, release P B X J r d y) (hj : ∀ d ∈ J, d ≤ H)
    (x : Fin (H+H) → Ω) :
    g*H ≤ ∑ d ∈ J, ∑ j ∈ range (H+H), credit P B X J r g d j x := by
  let f (i d : ℕ) := credit P B X J r g d (i+d) x
  have hc (i : ℕ) (hi : i ∈ range H) : g ≤ ∑ d ∈ J, f i d := by
    have ht := mem_range.mp hi
    let u : Fin (H+H) := ⟨i,by omega⟩
    obtain ⟨d,hd,hx⟩ := he (x u)
    have h1 := hj d hd
    apply le_trans _ (single_le_sum (f := f i) (fun _ _ => credit_nn P hg _ _ _) hd)
    unfold f
    rw [credit_eq P x (show u.val+d = i+d by rfl) (by omega),flag_true hx,mul_one]
  have hn := sum_le_sum hc
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm,sum_comm] at hn
  refine hn.trans (sum_le_sum ?_)
  intro d hd
  have hsub : (range H).image (fun i => i+d) ⊆ range (H+H) := by
    intro j he'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he'
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le (mem_range.mp hi) (hj d hd))
  have hi : Set.InjOn (fun i : ℕ => i+d) ↑(range H) :=
    fun _ _ _ _ he' => Nat.add_right_cancel he'
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => credit_nn P hg _ _ _))
  rw [sum_image hi]

lemma paid (h : Sieve P B X J r g C) (hg : 0 ≤ g)
    (he : ∀ y, ∃ d ∈ J, release P B X J r d y) (hj : ∀ d ∈ J, d ≤ H)
    (hk : J.card ≤ K) (z : ℝ) (x : Fin (H+H) → Ω) :
    exp (g*H/K) * flag (B^(H+H) * |series B X (H+H) x-z| ≤ 1/256) ≤
      ∑ d ∈ J, ledger P B X J r g d z (H+H) x := by
  by_cases hh : B^(H+H) * |series B X (H+H) x-z| ≤ 1/256
  · rw [flag_true hh,mul_one]
    let f := fun d => ∑ j ∈ range (H+H), credit P B X J r g d j x
    have hJ : J.Nonempty := ⟨0,h.delays.zero⟩
    obtain ⟨d,hd,hmax⟩ := J.exists_max_image f hJ
    have hK : 0 < (K:ℝ) := by exact_mod_cast (card_pos.mpr hJ).trans_le hk
    have hc : g*H/K ≤ f d := by
      rw [div_le_iff₀ hK,mul_comm (f d)]
      apply (total_credit hg he hj x).trans
      have hs := sum_le_sum hmax
      rw [sum_const,nsmul_eq_mul] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        (sum_nonneg fun _ _ => credit_nn P hg _ _ _))
    refine (exp_le_exp.mpr hc).trans (le_trans ?_ (single_le_sum (fun _ _ => ledger_nn P x) hd))
    unfold f ledger
    rw [Real.exp_sum]
    exact le_of_eq (prod_congr rfl (fun i hi => by
      rw [reward,check,flag_true (balance_close h.delays h.base h.support d z
        (mem_range.mp hi) x hh),mul_one]))
  rw [flag_false hh,mul_zero]
  exact sum_nonneg fun _ _ => ledger_nn P x

lemma narrow (h : Sieve P B X J r g C) (hg : 0 ≤ g)
    (he : ∀ y, ∃ d ∈ J, release P B X J r d y) (hj : ∀ d ∈ J, d ≤ H)
    (hk : J.card ≤ K) (z : ℝ) :
    (P.iid (Fin (H+H))).pr (fun x => B^(H+H) * |series B X (H+H) x-z| ≤ 1/256) ≤
    K * (2*C)^(H+H) / exp (g*H/K) := by
  rw [le_div_iff₀' (exp_pos _),Law.pr,← Law.mul]
  apply (Law.mono _ (paid h hg he hj hk z)).trans
  rw [Law.sumE _ J (fun d => ledger P B X J r g d z (H+H))]
  have hs := sum_le_sum (s := J) (fun d _ => ledger_bound (T := H+H) h d z)
  rw [sum_const,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by have := h.pos; positivity))

lemma widen (P : Law Ω) (X : Ω → ℝ) {R p : ℝ} (hR : 0 < R)
    (hp : ∀ z, P.pr (fun x => R*|X x-z| ≤ 1/256) ≤ p) (z : ℝ) :
    smallPr P X R z ≤ 67*p := by
  let I := Icc (-33:ℤ) 33
  let a := fun i : ℤ => z+i/(256*R)
  have hh := sum_le_sum (s := I) (fun i _ => hp (a i))
  rw [sum_const,show I.card = 67 by decide,nsmul_eq_mul,Nat.cast_ofNat] at hh
  refine le_trans ?_ hh
  simp only [Law.pr,← Law.sumE]
  apply P.mono
  intro x
  by_cases he : R*|X x-z| ≤ 1/8
  · let t := 256*R*(X x-z)
    let i := round t
    have hi : |t-i| ≤ 1/2 := abs_sub_round t
    have ht : |t| ≤ 32 := by
      unfold t
      rw [abs_mul,abs_of_pos (by positivity : 0 < 256*R)]
      linarith
    have hm : i ∈ I := by
      apply mem_Icc.mpr
      have h1 : (-33:ℝ) ≤ (i:ℝ) := by linarith [(abs_le.mp hi).2,(abs_le.mp ht).1]
      have h2 : (i:ℝ) ≤ 33 := by linarith [(abs_le.mp hi).1,(abs_le.mp ht).2]
      exact_mod_cast (And.intro h1 h2)
    have hu : R * |X x-a i| ≤ 1/256 := by
      have h1 : t-i = 256*R*(X x - a i) := by unfold t a; field_simp; ring
      rw [h1,abs_mul,abs_of_pos (by positivity : 0 < 256*R)] at hi
      linarith
    refine le_trans ?_ (single_le_sum (f := fun j => flag (R*|X x-a j| ≤ 1/256)) (fun _ _ => flag_nonneg _) hm)
    exact flag_mono (fun _ => hu)
  rw [flag_false he]
  exact sum_nonneg fun _ _ => flag_nonneg _

end
end Astra.Square.Delay
