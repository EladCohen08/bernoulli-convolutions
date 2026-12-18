import Renyi.RStep
import Renyi.SqSummable
import Renyi.SqUpper
import Renyi.SqBarrier

/-! # Uniform sampling and summability for aligned translations -/
open Finset Real
open scoped Classical
namespace Astra.Translate
open Square
noncomputable section

open Filter
variable {β A M U L q : ℝ} {k l : ℝ → ℝ} {n : ℕ}

lemma bound_incr (h : bounded β k n M) (h' : M ≤ U) : bounded β k n U :=
  fun m hm z s hs => (h m hm z s hs).trans h'

private lemma ratio_step {u v C t : ℝ} (ht : 1 ≤ t) (hu : u ≤ C*t/(t+1))
    (hv : v ≤ u + v/(t+1)^2) : v ≤ C*(t+1)/(t+1+1) := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < 1 - 1/(t+1)^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith
  apply le_of_mul_le_mul_left _ h1
  have h2 : (1 - 1/(t+1)^2) * (C*(t+1)/(t+1+1)) = C*t/(t+1) := by
    field_simp
    ring
  rw [h2]
  apply le_trans _ hu
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith

lemma local_of_step (hb : 1 < β) (hz : k 0 = 0) (hk : ∀ z, l z ≤ k z)
    (ht : Dyad.Translated β l) (h : ∀ᶠ n in atTop, Step β k n) :
    ∃ K : ℝ, 0 < K ∧ Local β k K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have hn := (hN N le_rfl).2
  obtain ⟨C,hC,hc⟩ := ht 1 one_pos
  let K := 2*(C*exp N)
  have hK : 0 < K := by unfold K; positivity
  have hh (j : ℕ) (hj : N ≤ j) : bounded β k (j+1) (K*j/(j+1)) := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro m hm z s hs
      have h1 : weights β k m s ≤ ∑ i ∈ s, score β l m i :=
        sum_le_sum fun i _ => exp_le_exp.mpr (neg_le_neg (sum_le_sum fun _ _ => hk _))
      refine (h1.trans (hc m z s hs)).trans (le_trans (b := C*exp N) ?_ ?_)
      · rw [one_mul]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by exact_mod_cast Nat.le_of_lt_succ hm)) hC.le
      rw [le_div_iff₀ (by positivity)]
      unfold K
      nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ N by exact_mod_cast hn)
        (by positivity : 0 ≤ C*exp N)]
    | succ j hj ih =>
      have hp : 0 < (j:ℝ) := by exact_mod_cast hn.trans hj
      have hM : 0 < K*j/(j+1) := by positivity
      have h1 := (hN (j+1) (by omega)).1 _ hM ih
      push_cast at h1 ⊢
      refine bound_incr h1 (ratio_step (by exact_mod_cast hn.trans hj) le_rfl ?_)
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
  refine ⟨K,hK,fun n z s hs => ?_⟩
  exact (hh (N+n) (by omega) n (by omega) z s hs).trans (le_trans (b := K)
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    (le_mul_of_one_le_right hK.le (mass_one (by linarith) hz n)))

lemma upper (hb : 1 < β) (h : Vertical β k q) : Upper β k q := by
  intro w hw hw' η hη
  have he : 0 < η/2 := by positivity
  obtain ⟨J,hJ⟩ := h w hw hw' _ he
  refine ⟨J + (3*(η/2)/2-log ((η/2)/2)),?_⟩
  intro n Ω _ P hp Y hy
  have hp' : 0 < β := by linarith
  have h1 := P.H_width hp (fun x => ⌊Y x/β^n⌋) (n+1) (fun x => floor_range (by positivity) (hy x))
  rw [Nat.cast_add,Nat.cast_one,show 2*((n:ℝ)+1)+1=2*n+3 by ring] at h1
  linarith only [hJ n P hp Y,log_affine he n,h1]

theorem shells {C D : ℝ} (hb : 1 < β) (hb' : 2 ≤ β^2)
    (hc : Controls k C) (hd : 0 < D) (hz : k 0 = 0) (hk : AddCost k D)
    (hw : RapidWindows β k) (hf : Diverges β k) (ht : Tidy β k A)
    (he : Function.Even k) (ha : Align β k A)
    (hq : 0 < q) (hq1 : q < 1) (hl : Gentle β l L) (hL : 0 ≤ L)
    (hkl : ∀ x, l x ≤ q*k x) (hs : Dyad.Translated β l) : SummableShells β k := by
  have hu := vertical hb hl hL hkl hs
  have h1 := cutoff_of_vertical hb hc hd hz hk hw hq hq1 hu ht
  have h2 := separate hb hb' ht hd hk hf
  have h3 := step hb ht he ha h1 h2
  obtain ⟨K,hK,hloc⟩ := local_of_step hb hz (fun z =>
    (hkl z).trans (mul_le_of_le_one_left (ht.pos z) hq1.le)) hs h3
  exact summable_shells hb ht hloc hK he
    (barrier_of_upper hb hc hd hz hk hw hq hq1 (upper hb hu) ht hf)

end
end Astra.Translate
