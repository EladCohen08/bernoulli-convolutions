import Renyi.WShift
import Renyi.WGauge

/-! # Rigidity of bounded lifts over a small real interval -/
open Finset Real
open scoped Classical
namespace Astra.Spacing
open Square Orders
open Filter
open Many (Alphabet Word val prob)
noncomputable section
variable {α : Type} [Fintype α] {β δ s t v : ℝ} {m n : ℕ} {A : Alphabet α}
open Topology Metric
variable {M x w : ℝ} {g : ℝ →+ ℂ} {y z b : ℂ}

lemma shift_close (hw : 0 < w) (hw' : w < δ) (v : ℝ) :
    |v - ⌊v⌋| < 1 ∧ |v*w + ((-⌊v⌋:ℤ):ℝ)*w| < δ := by
  have hl := Int.floor_le v
  have hr := Int.lt_floor_add_one v
  rw [Int.cast_neg,← add_mul,← sub_eq_add_neg,abs_mul,abs_of_pos hw]
  have he : |v-⌊v⌋| < 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith
  exact ⟨he,(mul_lt_mul_of_pos_right he hw).trans (by rwa [one_mul])⟩

lemma zero_lift (hm : Bound A β δ M g 0 0) (hne : z ≠ (β:ℂ))
    (hw : 0 < w) (hw' : w < δ) (hl : LimitShift A β g w b)
    (hl' : LimitShift A β g (β*w) (z*b)) : b = 0 := by
  by_contra hn
  have hd := norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr hne) hn)
  obtain ⟨n,hn'⟩ := exists_nat_gt ((M+‖b‖)/‖(z-β)*b‖)
  rw [div_lt_iff₀ hd] at hn'
  let v := (n:ℝ)*β
  let k := -⌊v⌋
  have h := (hm.zadd hl' n).zadd hl k
  have he := h 0 ⟨0,Occur.zero _ _ _⟩ (by
    simpa only [v,Nat.cast_ofNat,Int.cast_natCast,zero_add,mul_assoc] using (shift_close hw hw' v).2)
  simp only [map_zero,zero_add,Int.cast_natCast] at he
  let d := ((v-⌊v⌋:ℝ):ℂ)*b
  have hd' : ‖d‖ ≤ ‖b‖ := by
    unfold d
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg b) (shift_close hw hw' v).1.le
  have hle : ‖(n:ℂ)*((z-β)*b)‖ ≤ M+‖b‖ := by
    have e : (n:ℂ)*((z-β)*b) = (n:ℂ)*(z*b) + k*b - d := by
      unfold d k v
      push_cast
      ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add he hd')
  rw [norm_mul,Complex.norm_natCast] at hle
  exact hn'.not_ge hle

lemma complex_large (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A β ρ) (hb : 1 < β)
    (hd : 0 < δ) (hg : ∀ x, g (β*x) = z*g x) (hne : z ≠ (β:ℂ))
    (D : Gauge β) (he : ∀ x, D.f x = ‖g x‖) (M : ℝ) :
    ∃ t, Offset A β t ∧ |t| < δ ∧ M < D.f t := by
  by_contra! hh
  have hm : Bound A β δ M g 0 0 := by
    intro t ht hs
    simpa only [he,add_zero] using hh t ht (by simpa only [add_zero] using hs)
  obtain ⟨w,b,hw,hw',hl,hl'⟩ := limitShift_exists h hb hd hg hm
  have hb' := zero_lift hm hne hw hw' hl hl'
  obtain ⟨t,ht,ht'⟩ := D.unbounded A hb M
  have hs := (shift_close hw hw' (t/w)).2
  rw [div_mul_cancel₀ _ hw.ne'] at hs
  have hle := hm.zadd hl (-⌊t/w⌋) t ht (by rw [zero_add];exact hs)
  rw [he] at ht'
  exact ht'.not_ge (by simpa [hb'] using hle)

end
end Astra.Spacing
