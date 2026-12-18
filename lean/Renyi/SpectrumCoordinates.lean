import Renyi.AllOrders

/-! # Coordinates, repeated letters and unused letters for the entropy profile -/
open Real Filter Topology Finset MeasureTheory
open scoped Classical ENNReal
namespace Astra.RandomSeries
open Low (discrete rates AllOrders)
noncomputable section

variable {α γ : Type} [Fintype α] [Fintype γ] [MeasurableSpace α] [MeasurableSpace γ]
    {p : Measure α} {σ : Measure γ} {d : α → ℝ} {f : γ → α}
    (C : Many.Coordinates p d) (l : ℝ)

lemma shannon_eq (n : ℕ) : shannon p d l n = Many.entropy C.A l n := by
  rw [Renyi.entropy_eq,Renyi.grouped C.A l n (fun x => -log (Renyi.weight C.A l n x))]
  simp only [shannon,atom_eq C,weight,Tensor.Law.wt,Many.letters,C.weights]

lemma block_all (q : ℝ) (n : ℕ) : blockEntropy p d l q n = Renyi.H C.A l q n := by
  have he : Renyi.Z C.A l q n =
      ∑ w : Fin n → α, weight p w * atom p d l w ^ (q-1) := by
    calc
      _ = ∑ x ∈ Renyi.atoms C.A l n, Renyi.weight C.A l n x *
          Renyi.weight C.A l n x ^ (q-1) := by
        apply sum_congr rfl
        intro x hx
        rw [mul_comm,← rpow_add_one (Renyi.weight_pos C.A l hx).ne',sub_add_cancel]
      _ = _ := by
        rw [Renyi.grouped C.A l n (fun x => Renyi.weight C.A l n x ^ (q-1))]
        simp only [atom_eq C,weight,Tensor.Law.wt,Many.letters,C.weights]
  rw [blockEntropy,Renyi.H,he]

lemma entropy_eq (q : ℝ≥0∞) (n : ℕ) : entropy p d l q n = discrete C.A l q n := by
  simp only [entropy,discrete,max_eq C,shannon_eq C,block_all C]

lemma profile_eq : profile p d l = rates C.A l := by
  funext q
  simp only [Low.rates_inf,profile,entropy_eq C]

variable [MeasurableSingletonClass α] [MeasurableSingletonClass γ]
    [IsProbabilityMeasure p] [IsProbabilityMeasure σ] (hf : σ.map f = p) (d' : α → ℝ)

include hf in
lemma shannon_map (n : ℕ) : shannon p d' l n = shannon σ (d' ∘ f) l n := by
  unfold shannon
  rw [expect_map hf n (fun w => -log (atom p d' l w))]
  simp only [atom_map hf]
  rfl

include hf in
lemma entropy_map (q : ℝ≥0∞) (n : ℕ) :
    entropy p d' l q n = entropy σ (d' ∘ f) l q n := by
  simp only [entropy,shannon_map _ hf,block_map hf,largest_map hf]

include hf in
lemma profile_map : profile p d' l = profile σ (d' ∘ f) l := by
  funext q
  simp only [profile,entropy_map _ hf]

def FullLaw (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ) (l : ℝ) :=
  (∀ q, Tendsto (fun n : ℕ => entropy p d l q n / n) atTop (𝓝 (profile p d l q))) ∧
  AllOrders (distribution p d l) (transform (profile p d l) (log |l|⁻¹))

variable {l}

include C in
lemma full_coordinates (hl : l ≠ 0) (hu : |l| < 1) : FullLaw p d l := by
  unfold FullLaw
  simp only [entropy_eq C,profile_eq C,distribution_eq C l hu]
  refine ⟨Low.discrete_limit C.A l,?_⟩
  let c := C.c / (1-l)
  have he (x y : ℝ) : dist (c+C.b*x) (c+C.b*y) = C.b * dist x y := by
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos C.pos]
  exact (Low.signed_all C.A hl hu).map (by fun_prop) (inv_pos.mpr C.pos) C.pos
    (fun x y => by rw [he,inv_mul_cancel_left₀ C.pos.ne']) (fun x y => (he x y).le)

lemma full_constant (hl : l ≠ 0) (hu : |l| < 1) {c : ℝ} (hd : ∀ i, d i = c) :
    FullLaw p d l := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure p
  have he (q n) : entropy p d l q n = 0 := by
    simp only [entropy,shannon,blockEntropy,largestAtom,constant_atom p l hd,ciSup_const,
      one_rpow,mul_one,weights_one,log_one,neg_zero,zero_div,mul_zero,sum_const_zero,ite_self]
  have hp : profile p d l = fun _ => 0 := by
    funext q
    simp only [profile,he,zero_div,ciInf_const]
  have hf : transform (fun _ => 0) (log |l|⁻¹) = fun _ => 0 :=
    funext (transform_const_zero (Low.gap_pos hl hu))
  rw [FullLaw,hp,hf,constant_distribution p l hd]
  exact ⟨fun q => by simp only [he,zero_div]; exact tendsto_const_nhds,Low.all_dirac _⟩

lemma full_positive (hp : ∀ i, 0 < p.real {i}) (hl : l ≠ 0) (hu : |l| < 1) :
    FullLaw p d' l := by
  rcases constant_or_values d' with ⟨_,h⟩|h
  · exact full_constant hl hu h
  obtain ⟨D⟩ := Many.normalize p d' hp h
  exact full_coordinates D hl hu

theorem full (p : Measure α) [IsProbabilityMeasure p] (d : α → ℝ)
    (hl : l ≠ 0) (hu : |l| < 1) : FullLaw p d l := by
  obtain ⟨τ,ht,hp,hf'⟩ := support_law p
  unfold FullLaw
  simp only [distribution_map hf',entropy_map _ hf',profile_map _ hf']
  exact full_positive _ hp hl hu

end
end Astra.RandomSeries
#print axioms Astra.RandomSeries.full
