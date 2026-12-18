import Renyi.MCertificate
import Renyi.CutStatement
import Renyi.MPositiveReal

/-! # Polynomially bounded lists for arbitrary finite real observations -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
noncomputable section
variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : Ω → ℝ} {l b c K : ℝ} {m : ℕ}

lemma Path.boundary (U : Path T l α)
    (h : Many.ListBound U.A l (Many.val U.A m l) K) :
    U.code.Boundary m K := by
  intro n z
  obtain ⟨L,hL,hh⟩ := h n z
  refine ⟨L,hL,fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := U.read_mem m x
  obtain ⟨v,hv⟩ := U.read_mem n (T^[m] x)
  rw [← hu]
  apply hh u v
  rw [hu,hv,← hx,U.code.append]
  rfl

lemma Path.affine_boundary [Nonempty Ω] (U : Path T l α)
    (hd : Measurable d) (hf : (Set.range d).Finite)
    (ha : ∀ x, d x = c + b*U.A.d (U.f x)) (hb : 0 < b)
    (h : U.code.Boundary m K) :
    (observeCode U.mt hd hf U.pos.ne').Boundary m K := by
  intro n z
  let g (k : ℕ) := ∑ i ∈ range k, l^i*c
  obtain ⟨L,hL,hh⟩ := h n ((z-g (m+n))/b)
  refine ⟨L.image (fun w => g m + b*w),(Nat.cast_le.mpr card_image_le).trans hL,fun x hx => ?_⟩
  change observation T d l (m+n) x = z at hx
  refine mem_image.mpr ⟨_,hh x ?_,(U.affine_observation ha m x).symm⟩
  rw [← hx,U.affine_observation ha]
  unfold g
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hb.ne']

theorem positive_lists [Nonempty Ω] (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : 0 < l) (hu : l < 1) :
    ∃ (C : ℝ) (s : ℕ), 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      (observeCode ht hd hf hl.ne').Boundary m (C*(m:ℝ)^s) := by
  refine normalize ht hd hf hl hu ?_
  intro S _ U b c hb ha
  obtain ⟨C,s,hC,hk⟩ := Renyi.all_lists U.A hl hu
  refine ⟨max C 1,s,le_max_right _ _,fun m hm => ?_⟩
  have h := U.affine_boundary hd hf ha hb (U.boundary (hk m hm))
  intro n z
  obtain ⟨L,hL,he⟩ := h n z
  rw [Real.rpow_natCast] at hL
  exact ⟨L,hL.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)),he⟩

theorem positive_bounds (hT : MeasurePreserving T P P) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : 0 < l) (hu : l < 1) :
    ∃ (E : ℝ) (s : ℕ), 0 ≤ E ∧ ∀ (m : ℕ) (D : ℝ), 0 < m → 1 ≤ D →
      CutBound P T d l m D →
      entropy P T d l m - (E + s*log m) - log D ≤ m*entropyRate P T d l ∧
      m*entropyRate P T d l ≤ entropy P T d l m := by
  have : Nonempty Ω := (ae_of_all P fun _ => trivial).exists.nonempty
  obtain ⟨C,s,hC,hk⟩ := positive_lists hT.measurable hd hf hl hu
  let A := observeCode hT.measurable hd hf hl.ne'
  refine ⟨log C,s,log_nonneg hC,fun m D hm hD h => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := A.certificate hT hm (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hm'))
    (hk m hm) hD h
  rw [log_mul (zero_lt_one.trans_le hC).ne' (by positivity),log_pow] at hh
  exact hh

end
end Astra.Stationary
