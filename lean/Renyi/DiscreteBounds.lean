import Renyi.SmallBlock

/-! # Uniform finite estimates for the full entropy profile -/
open Real Finset Filter Topology
open scoped Classical ENNReal
namespace Astra.Low
open Many (Alphabet Word val)
open Renyi (H h)
open Orders (topAtom)
noncomputable section

variable {α : Type} [Fintype α] (A : Alphabet α) (l : ℝ)

lemma H_limit_top (n : ℕ) :
    Tendsto (fun q : ℝ => H A l q n) atTop (𝓝 (-log (topAtom A l n))) := by
  have ht := Orders.ratio_infinity.mul_const (-log (topAtom A l n))
  rw [one_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
    exact (Orders.topAtom_sandwich A l hq n).1
  filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
  exact (Orders.topAtom_sandwich A l hq n).2

lemma discrete_subadd (r : ℝ≥0∞) : Subadditive (discrete A l r) := by
  intro i j
  rcases order_cases r with rfl|rfl|⟨q,rfl,hq,he⟩
  · simp only [discrete,↓reduceIte]
    apply le_of_tendsto_of_tendsto (H_limit_top A l (i+j))
      ((H_limit_top A l i).add (H_limit_top A l j))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact Renyi.H_subadditive A l ht i j
  · simp only [discrete,ENNReal.one_ne_top,↓reduceIte]
    exact Many.subadditive A l i j
  simp only [discrete,ite_eq_right ENNReal.ofReal_ne_top,ite_eq_right (cast_ne_one hq he),
    ENNReal.toReal_ofReal hq]
  rcases lt_or_gt_of_ne he with h|h
  · exact small_subadd A l h i j
  exact Renyi.H_subadditive A l h i j

lemma discrete_range (r : ℝ≥0∞) (n : ℕ) :
    0 ≤ discrete A l r n ∧ discrete A l r n ≤ log (Renyi.atoms A l n).card := by
  have he : Many.entropy A l n ≤ log (Renyi.atoms A l n).card :=
    (Square.wordLaw A n).H_small (Free.full_word A n) (val A n l) (Renyi.atoms A l n)
      (fun x => mem_image_of_mem _ (mem_univ x))
  rcases order_cases r with rfl|rfl|⟨q,rfl,hq,hne⟩
  · simp only [discrete,↓reduceIte]
    have h2 : (1:ℝ) < 2 := by norm_num
    exact ⟨neg_nonneg.mpr (log_nonpos (Orders.topAtom_pos A l _).le (Orders.topAtom_le A l _)),
      (Orders.topAtom_sandwich A l h2 n).1.trans ((Renyi.H_le_Shannon A l h2 n).trans he)⟩
  · simp only [discrete,ENNReal.one_ne_top,↓reduceIte]
    exact ⟨Many.entropy_nonneg ..,he⟩
  simp only [discrete,ite_eq_right ENNReal.ofReal_ne_top,ite_eq_right (cast_ne_one hq hne),
    ENNReal.toReal_ofReal hq]
  rcases lt_or_gt_of_ne hne with hu|hu
  · refine ⟨H_small_nonneg A l hu n,?_⟩
    have hn : (Renyi.atoms A l n).Nonempty :=
      ⟨_,mem_image_of_mem _ (mem_univ (fun _ => A.left))⟩
    have hp : 0 < ((Renyi.atoms A l n).card:ℝ) := by exact_mod_cast card_pos.mpr hn
    have h1 := cost_of_merging (f := Renyi.weight A l n) (s := Renyi.atoms A l n)
      (fun _ h => (Renyi.weight_pos A l h).le) hq hu
    rw [Renyi.weights_sum,one_rpow,mul_one] at h1
    have h2 := log_le_log (Renyi.z_pos A l q n) h1
    rw [log_rpow hp] at h2
    rwa [H_small A l hu,div_le_iff₀' (sub_pos.mpr hu)]
  exact ⟨Renyi.H_nonneg A l hu n,(Renyi.H_le_Shannon A l hu n).trans he⟩

lemma rates_nn (r : ℝ≥0∞) : 0 ≤ rates A l r :=
  ge_of_tendsto (discrete_limit A l r) (Eventually.of_forall fun i =>
    div_nonneg (discrete_range A l r i).1 (by positivity))

lemma discrete_lower (r : ℝ≥0∞) {m : ℕ} (hm : 0 < m) :
    m * rates A l r ≤ discrete A l r m := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ,← le_div_iff₀' (by positivity),rates_inf]
    exact ciInf_le (f := fun j : ℕ => discrete A l r (j+1) / ((j:ℝ)+1))
      ⟨0,by rintro _ ⟨j,rfl⟩; exact div_nonneg (discrete_range A l r _).1 (by positivity)⟩ n

variable {l}

theorem discrete_upper (hl : 0 < l) (r : ℝ≥0∞) {m : ℕ} (hm : 0 < m)
    {K : ℝ} (hK : 0 < K) (hk : Many.ListBound A l (val A m l) K) :
    discrete A l r m - log K ≤ m * rates A l r := by
  rcases order_cases r with rfl|rfl|⟨q,rfl,hq,he⟩
  · simp only [discrete,rates,↓reduceIte]
    apply le_of_tendsto_of_tendsto ((H_limit_top A l m).sub_const (log K))
      ((Orders.h_limit_infty A l).const_mul (m:ℝ))
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact (Renyi.rate_bounds A l hl ht hm hK hk).1
  · simp only [discrete,rates,ENNReal.one_ne_top,↓reduceIte]
    exact Many.list_bound A hl hm hK hk
  rw [discrete,ite_eq_right ENNReal.ofReal_ne_top,ite_eq_right (cast_ne_one hq he),
    ENNReal.toReal_ofReal hq,rates_finite A l hq he]
  rcases lt_or_gt_of_ne he with h|h
  · exact (small_bounds A hl hq h hm hK hk).1
  exact (Renyi.rate_bounds A l hl h hm hK hk).1

end
end Astra.Low
#print axioms Astra.Low.discrete_upper
