import Renyi.ORoute

/-! # A bound for the affinity of a translated sum of many iid noises -/
open Finset Real
open scoped Classical
namespace Astra.Orders
open Square
open Many (Alphabet)
noncomputable section
variable {Ω ι S α : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype α]
variable {P : Law Ω} (Q : Law S) {Z : Ω → ℤ} {β t θ q a d ε δ : ℝ} {J l k : ℕ}
    {A : Alphabet α}

lemma Noise.regrid (h : Noise P Z β δ (J*l*(k+1))) :
    Noise P Z (β^J) (δ*J) (l*(k+1)) := by
  refine ⟨h.full,fun x => ?_,fun v => ?_⟩
  · rw [← pow_mul,← Nat.mul_assoc]
    exact h.width x
  refine (h.atom v).trans_eq ?_
  push_cast; ring_nf

theorem scatter (hb : 1 < β) (hq : 1 < q) (hd : 0 < d) (ht' : 0 < θ)
    (hJ : 0 < J) (hl : 0 < l) (hk : 4 ≤ θ*k) (he : economical (δ*J))
    (htheta : 2*θ = (δ*J)/(8*heat (β^J))) (hs : Sparse A β q a d ε (J*l))
    (ht : 2*β^(J*l) ≤ t) (hu : t ≤ 4*β^(J*l)) (hm : (Fintype.card ι:ℝ) = t^2)
    (h : Noise P Z β δ (J*l*(k+1))) (I : S → ℤ) (s : Finset ℤ)
    (hR : 2 ≤ β^J) :
    let L := J*l
    let n := L*(k+1)
    affinity s (density A β q n) (hist (Q.prod (P.iid ι)) (travel Z I)) ≤
      √(coarse A β q n) * √(t^2 * exp (-(δ/8)*n)) +
        l*(gauge t (d*L) θ k * (3*β^L * (exp ((ε-a/2)*L*k)*entry q))) := by
  intro L n
  let R := β^J
  let M := l*(k+1)
  let Y := normalized R M Z
  let U := Q.prod (P.iid ι)
  have hn := h.regrid
  have hr : 1 < R := one_lt_pow₀ hb hJ.ne'
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have heq : β^L = R^l := pow_mul β J l
  rw [pow_mul] at ht hu
  have hd' : 0 ≤ d*(L:ℝ) := by positivity
  obtain ⟨c,hc⟩ := tiles_exist hR Y
  let F := avoid Z P R θ c M (S := S) (ι := ι)
  let G := chosen Z P R t θ c l k (S := S) (ι := ι)
  have hh (w : S × (ι → Ω)) : 1 ≤ F w + ∑ o ∈ range l, G o w :=
    offset_pay P h.full hr hc hl hm ht0 hk ht'.le w.2
  refine (batch_affinity (P := U) (travel Z I) (F := F) (G := G) (fun _ => avoid_nn ..)
    (fun _ _ => flag_nonneg _) hh).trans (add_le_add ?_ ?_)
  · have ha : U.E F ≤ t^2 * exp (-(δ/8)*n) := by
      refine (avoidance (ι := ι) Q hn hr (by positivity) hc he htheta).trans_eq ?_
      rw [hm]
      unfold n L
      push_cast
      ring_nf
    exact affinity_le (density_nn _ _ _ _) (batch_nn U _ (fun _ => avoid_nn ..))
      (density_sum A β hq n s) ((batch_sum U _ (fun _ => avoid_nn ..) s).trans ha)
  have ho (o) (ho : o ∈ range l) :
      affinity s (density A β q n) (batch U (travel Z I) (G o)) ≤
      gauge t (d*L) θ k * (3*β^L * (exp ((ε-a/2)*L*k)*entry q)) := by
    have ho' := (mem_range.mp ho).le
    obtain ⟨W,hw,hw'⟩ := route Q h.full hr ht hu hm hc ho' I hd' θ
    have hw0 : Flow (β^L) (d*L) W := heq.symm ▸ hw
    have ha := sparse_terminal A hb hq hs hw0 (Nat.mul_le_mul_left J ho') s (k := k)
    rw [← Nat.mul_sub,pow_mul β J (l-o)] at ha
    refine (bound_batch (w := fun v => W k (project (R^(l-o)) v)) hw' (gauge_pos ht0 _ _ _).le).trans ?_
    exact mul_le_mul_of_nonneg_left ha (gauge_pos ht0 _ _ _).le
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum ho

end
end Astra.Orders
