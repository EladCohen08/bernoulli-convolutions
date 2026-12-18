import Renyi.Lists

/-! # Counting distinguishable points in a rectangular box -/
open Real Finset
open scoped Classical
namespace Astra.Renyi
noncomputable section

theorem grid {ι γ : Type} [Fintype ι] (S : Finset γ) (f : γ → ι → ℝ)
    (B T : ι → ℝ) (ht : ∀ i, 0 ≤ T i)
    (hb : ∀ z ∈ S, ∀ i, |f z i| ≤ B i)
    (hs : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → ∃ i, 1 ≤ |f z i - f w i| * T i)
    (hB : ∀ i, 0 ≤ B i) :
    (S.card:ℝ) ≤ ∏ i, (1 + 2 * B i * T i) := by
  let g (z : γ) (i : ι) := (f z i + B i)*T i
  let W (i : ι) := 2 * B i * T i
  have hw (i) : 0 ≤ W i := mul_nonneg (by have := hB i; positivity) (ht i)
  have hg (z) (hz : z ∈ S) (i) : 0 ≤ g z i ∧ g z i ≤ W i := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hb z hz i)
    exact ⟨mul_nonneg (by linarith) (ht i),mul_le_mul_of_nonneg_right (by linarith) (ht i)⟩
  let G (z : γ) (i : ι) := ⌊g z i⌋₊
  let L (i : ι) := range (⌊W i⌋₊+1)
  have hc : S.card ≤ (Fintype.piFinset L).card := by
    refine card_le_card_of_injOn G (fun z hz => Fintype.mem_piFinset.mpr (fun i =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hg z hz i).2)))) ?_
    intro z hz w hww he
    by_contra hn
    obtain ⟨i,hi⟩ := hs z hz w hww hn
    have hh : ⌊g z i⌋₊ = ⌊g w i⌋₊ := congrFun he i
    have h1 := Nat.lt_floor_add_one (g z i)
    have h2 := Nat.floor_le (hg z hz i).1
    rw [hh] at h1 h2
    have hh' : |g z i - g w i| < 1 :=
      abs_lt.mpr (by constructor <;> linarith [Nat.lt_floor_add_one (g w i),Nat.floor_le (hg w hww i).1])
    rw [show g z i - g w i = (f z i - f w i) * T i by unfold g; ring,
      abs_mul,abs_of_nonneg (ht i)] at hh'
    exact hi.not_gt hh'
  rw [Fintype.card_piFinset] at hc
  refine le_trans (Nat.cast_le.mpr hc) ?_
  simp only [L,card_range,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    (add_le_add_left (Nat.floor_le (hw i)) 1).trans_eq (add_comm _ _))

end
end Astra.Renyi
