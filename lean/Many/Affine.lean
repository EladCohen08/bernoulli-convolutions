import Many.Pure

/-! # General finite digit laws and affine invariance -/
open MeasureTheory Finset Real
open scoped Classical
namespace Astra.Many
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (d : α → ℝ)

def distribution (lam : ℝ) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω : ℕ → α => ∑' j, lam^j * d (ω j))

instance (lam : ℝ) : IsProbabilityMeasure (distribution μ d lam) := by
  unfold distribution
  infer_instance

def blockEntropy (lam : ℝ) (n : ℕ) :=
  let W (u : Fin n → α) := ∏ j, μ.real {u j}
  let S (u : Fin n → α) := ∑ j : Fin n, lam^(j:ℕ) * d (u j)
  ∑ u, W u * -log (∑ v, if S v = S u then W v else 0)

def entropyRate (lam : ℝ) := ⨅ n : ℕ, blockEntropy μ d lam (n+1) / ((n:ℝ)+1)

structure Coordinates where
  A : Alphabet α
  c : ℝ
  b : ℝ
  pos : 0 < b
  weights : ∀ i, A.p i = μ.real {i}
  digits : ∀ i, d i = c + b * A.d i

theorem normalize (hw : ∀ i, 0 < μ.real {i}) (hne : ∃ i j, d i < d j) :
    Nonempty (Coordinates μ d) := by
  obtain ⟨i,j,hij⟩ := hne
  have h : (univ : Finset α).Nonempty := ⟨i,mem_univ i⟩
  obtain ⟨l,_,hl⟩ := exists_min_image univ d h
  obtain ⟨r,_,hr⟩ := exists_max_image univ d h
  have hb : 0 < d r - d l := by linarith [hl i (mem_univ i),hr j (mem_univ j)]
  let A : Alphabet α := {
    p := fun k => μ.real {k}
    pos := hw
    total := by rw [sum_measureReal_singleton,coe_univ,probReal_univ]
    d := fun k => (d k - d l)/(d r - d l)
    lo := fun k => div_nonneg (sub_nonneg.mpr (hl k (mem_univ k))) hb.le
    hi := fun k => (div_le_one hb).mpr (by linarith [hr k (mem_univ k)])
    left := l
    right := r
    zero := by simp
    one := div_self hb.ne' }
  refine ⟨⟨A,d l,d r - d l,hb,fun _ => rfl,fun k => ?_⟩⟩
  change d k = d l + (d r-d l)*((d k-d l)/(d r-d l))
  rw [mul_div_cancel₀ _ hb.ne']
  ring

namespace Coordinates
variable {μ d} (C : Coordinates μ d)

include C in
lemma letter : letterLaw C.A = μ := by
  apply Measure.ext_of_singleton
  intro i
  rw [single,C.weights,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
lemma normalized (i : α) : C.A.d i = (d i - d C.A.left)/(d C.A.right - d C.A.left) := by
  rw [C.digits i,C.digits C.A.left,C.digits C.A.right,C.A.zero,C.A.one]
  simp [mul_div_cancel_left₀ _ C.pos.ne']

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
lemma entropy_eq (lam : ℝ) (n : ℕ) : blockEntropy μ d lam n = entropy C.A lam n := by
  let W (u : Fin n → α) := ∏ j, μ.real {u j}
  let S (u : Fin n → α) := ∑ j : Fin n, lam^(j:ℕ) * d (u j)
  have he (u) : S u = (∑ j : Fin n, lam^(j:ℕ)*C.c) + C.b * val C.A n lam u := by
    unfold S val term
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [C.digits]; ring
  have hw : W = (letters C.A n).wt := by
    funext u
    simp [W,Tensor.Law.wt,letters,C.weights]
  change Overlap.observed W S = _
  rw [hw]
  apply Overlap.observed_congr
  intro x y
  rw [he,he,add_right_inj,mul_right_inj' C.pos.ne']

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] in
lemma rate_eq (lam : ℝ) : entropyRate μ d lam = rate C.A lam := by
  simp only [entropyRate,rate,C.entropy_eq]

lemma law_eq {lam : ℝ} (hl : 0 < lam) (hu : lam < 1) :
    distribution μ d lam = (law C.A lam).map (fun x => C.c / (1-lam) + C.b*x) := by
  unfold law distribution
  rw [Measure.map_map (by fun_prop) (measurable_series C.A lam)]
  unfold seqLaw
  rw [C.letter]
  congr 1
  funext ω
  have h1 := (hasSum_geometric_of_lt_one hl.le hu).mul_left C.c
  have h2 := (summable_term C.A hl.le hu ω).hasSum.mul_left C.b
  have h := h1.add h2
  simp only [Function.comp_apply,series,div_eq_mul_inv]
  refine HasSum.tsum_eq ?_
  convert h using 1
  funext i
  rw [C.digits]
  ring

end Coordinates

lemma ac_affine {ν : Measure ℝ} {b : ℝ} (hb : 0 < b) (c : ℝ) (h : ν ≪ volume) :
    ν.map (fun x => c+b*x) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS he
  rw [Measure.map_apply (by fun_prop) hS]
  exact h (by rw [Overlap.volume_affine _ hb,he,mul_zero])

lemma affine_iff {ν : Measure ℝ} {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ν.map (fun x => c+b*x) ≪ volume ↔ ν ≪ volume := by
  refine ⟨fun h => ?_,ac_affine hb c⟩
  have h' := ac_affine (inv_pos.mpr hb) (-c/b) h
  rw [Measure.map_map (by fun_prop) (by fun_prop),show
    (fun x => -c/b + b⁻¹*x) ∘ (fun x => c+b*x) = id by
      funext x; simp only [Function.comp_apply,id]; field_simp; ring, Measure.map_id] at h'
  exact h'

lemma singular_affine {ν : Measure ℝ} {b : ℝ} (hb : 0 < b) (c : ℝ)
    (h : Measure.MutuallySingular ν volume) :
    Measure.MutuallySingular (ν.map (fun x => c+b*x)) volume := by
  obtain ⟨S,hm,hn,hv⟩ := h
  let g (x : ℝ) := -c/b+b⁻¹*x
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨g ⁻¹' S,hm.preimage hg,?_,?_⟩
  · rw [Measure.map_apply (by fun_prop) (hm.preimage hg),← Set.preimage_comp,
      show g ∘ (fun x => c+b*x) = id by
        funext x; simp only [g,Function.comp_apply,id]; field_simp; ring]
    exact hn
  · rw [← Set.preimage_compl]
    unfold g
    rw [Overlap.volume_affine _ (inv_pos.mpr hb),hv,mul_zero]

end
end Astra.Many
#print axioms Astra.Many.Coordinates.law_eq
