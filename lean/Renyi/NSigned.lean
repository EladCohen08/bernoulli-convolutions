import Renyi.NPositive
import Renyi.MEstimates

/-! # The moment dimension formula with dependence, including signed ratios -/
open Real MeasureTheory Filter Topology Metric
open scoped Classical
namespace Astra.Stationary
open Orders
noncomputable section

lemma even_to_all {F : ℕ → ℝ} {x c : ℝ}
    (h : Tendsto (fun n : ℕ => F (2*n) / n) atTop (𝓝 x))
    (hf : ∀ n, F (n+1) ≤ F n + c) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (x/2)) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h2 := (hn.const_div_atTop 1).const_add 2
  rw [add_zero] at h2
  have hm := ((Square.zoom_succ h).sub (hn.const_div_atTop c)).div h2 (by norm_num)
  have hp := (h.add (hn.const_div_atTop c)).div h2 (by norm_num)
  rw [sub_zero] at hm
  rw [add_zero] at hp
  have ho : Tendsto (fun n : ℕ => F (2*n+1) / (↑(2*n+1):ℝ)) atTop (𝓝 (x/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hp ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn'
      simp only [Pi.div_apply,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      rw [← sub_div,div_div]
      have he := hf (2*n+1)
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      rw [show (n:ℝ)*(2+1/n) = 2*n+1 by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Pi.div_apply,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    rw [← add_div,div_div]
    rw [show (n:ℝ)*(2+1/n) = 2*n+1 by field_simp]
    exact div_le_div_of_nonneg_right (hf _) (by positivity)
  have he : Tendsto (fun n : ℕ => F (2*n) / (↑(2*n):ℝ)) atTop (𝓝 (x/2)) := by
    refine (h.div_const 2).congr fun n => ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,div_div,mul_comm (n:ℝ)]
  rw [tendsto_def] at he ho ⊢
  intro s hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((show ∀ᶠ n : ℕ in atTop, F (2*n) / ↑(2*n) ∈ s from
    he s hs).and (ho s hs))
  refine eventually_atTop.mpr ⟨2*N,fun n hn' => ?_⟩
  have hh := hN (n/2) (by omega)
  change F n / n ∈ s
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · exact e.symm ▸ hh.1
  exact e.symm ▸ hh.2

variable {Ω : Type} [MeasurableSpace Ω] {T : Ω → Ω} {l q : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma LightCuts.paired (hc : LightCuts P T d l) :
    LightCuts P (T^[2]) (pair T d l) (l^2) := by
  obtain ⟨D,hD,h,he⟩ := hc
  refine ⟨fun n => D (2*n),fun _ => hD _,fun _ => pair_cut (h _),?_⟩
  have ht := (he.comp double_top).const_mul 2
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma entropy_R [Nonempty Ω] (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hq : 1 < q) (n : ℕ) :
    blockEntropy P T d l q n = (observeCode ht hd hf hl).R P q n := by
  rw [Code.R,Code.Z,Table.energy_eq _ _ hq]
  rfl

/-- A one-sided subexponential cut bound suffices. No invariance assumption
on the source is needed. The conclusion holds at every real order above one. -/
theorem moments (ht : Measurable T) (hd : Measurable d)
    (hf : (Set.range d).Finite) (hl : l ≠ 0) (hu : |l| < 1)
    (hc : LightCuts P T d l) (hq : 1 < q) :
    DimensionFormula P T d l q := by
  have hm : Measurable (pair T d l) := hd.add (measurable_const.mul (hd.comp ht))
  have h2 : l^2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  obtain ⟨hr,hs⟩ := positive_moments (ht.iterate 2) hm (pair_finite hf T l)
    (sq_pos_of_ne_zero hl) h2 hc.paired hq
  have he (n : ℕ) : blockEntropy P (T^[2]) (pair T d l) (l^2) q n =
      blockEntropy P T d l q (2*n) := by simp only [blockEntropy,pair_observation]
  simp_rw [he] at hr
  have : Nonempty Ω := (ae_of_all P (fun _ => True.intro)).exists.nonempty
  let C := observeCode ht hd hf hl
  have hh := even_to_all (F := blockEntropy P T d l q) (c := C.size) hr (by
    intro n
    rw [entropy_R ht hd hf hl hq,entropy_R ht hd hf hl hq]
    simpa only [Nat.cast_one,mul_one] using C.R_extend ht P hq n 1)
  have ha : rate P T d l q = rate P (T^[2]) (pair T d l) (l^2) q / 2 := hh.liminf_eq
  have hb : -log |l^2| = 2*(-log |l|) := by rw [abs_pow,log_pow]; push_cast; ring
  unfold DimensionFormula distribution
  rw [ha,div_div]
  unfold distribution at hs
  rw [pair_project T hf hu,hb] at hs
  exact ⟨hh,hs⟩

end
end Astra.Stationary
#print axioms Astra.Stationary.moments
