import Renyi.LGrouping
import Renyi.OSigned

/-! # Transfer a prefix list estimate to an arbitrary positive block law -/
open Real MeasureTheory Finset Filter Topology
open scoped Classical
namespace Astra.Stationary
open Orders Square
open Many (Alphabet Word val)
noncomputable section

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {A : Alphabet α} {l K q : ℝ} {m : ℕ} (C : Grouping A l m)
    {R : Law (Word α m)} (hr : R.Full)

lemma reweight_list (hk : Many.ListBound A l (val A m l) K) :
    Many.ListBound (Low.reweight C hr) (l^m)
      (val (Low.reweight C hr) 1 (l^m)) K := by
  intro k t
  obtain ⟨L,hL,he⟩ := Low.block_list C hr hk k t
  refine ⟨L.image (fun z => (z-C.c)/C.b),(Nat.cast_le.mpr card_image_le).trans hL,
    fun u v h => mem_image.mpr ⟨_,he u v h,?_⟩⟩
  change (val A m l (u 0)-C.c)/C.b = val C.A 1 (l^m) u
  rw [C.digits,add_sub_cancel_left,mul_div_cancel_left₀ _ C.pos.ne']
  simp [Many.val,Many.term]

omit [MeasurableSingletonClass α] in
lemma reweight_cell (u : Word (Word α m) 1) :
    (wordLaw (Low.reweight C hr) 1).cell (val (Low.reweight C hr) 1 (l^m)) u =
      R.cell (val A m l) (u 0) := by
  rw [← Law.coord_cell (ι := Fin 1) R 0 (val A m l) u]
  change (R.iid (Fin 1)).cell (val C.A 1 (l^m)) u = _
  rw [Law.cell_eq,Law.cell_eq]
  unfold Law.pr
  refine Law.cong _ fun y => ?_
  dsimp only
  rw [C.digits,C.digits]
  simp [Many.val,Many.term,mul_right_inj' C.pos.ne']

omit [MeasurableSingletonClass α] in
lemma reweight_energy (hq : 1 < q) :
    Renyi.Z (Low.reweight C hr) (l^m) q 1 = en R (val A m l) q := by
  rw [← exact_en,en_cell _ _ hq,en_cell _ _ hq]
  simp_rw [reweight_cell C hr]
  exact R.marginal 0 (fun y => R.cell (val A m l) y ^ (q-1))

lemma reweight_rate (hl : 0 < l) (hK : 0 < K)
    (hk : Many.ListBound A l (val A m l) K) (hq : 1 < q) :
    -log (en R (val A m l) q)/(q-1) - log K ≤ Renyi.h (Low.reweight C hr) (l^m) q := by
  have h := (Renyi.rate_bounds _ _ (pow_pos hl m) hq (by decide : 0 < 1) hK
    (reweight_list C hr hk)).1
  rwa [Nat.cast_one,one_mul,Renyi.H,reweight_energy C hr hq] at h

lemma reweight_second (hl : 0 < l) (hK : 0 < K)
    (hk : Many.ListBound A l (val A m l) K) {u t : ℝ} (hu : 0 < u)
    (he : ∀ x, R.cell (val A m l) x ≤ u*exp (-t)) :
    t - log u - log K ≤ Renyi.h (Low.reweight C hr) (l^m) 2 := by
  have hh := reweight_rate C hr hl hK hk (by norm_num : (1:ℝ)<2)
  rw [show (2:ℝ)-1=1 by norm_num,div_one] at hh
  refine le_trans ?_ hh
  have hp : 0 < en R (val A m l) 2 := by
    rw [← reweight_energy C hr (by norm_num)]
    exact Renyi.z_pos ..
  have hs : en R (val A m l) 2 ≤ u*exp (-t) := by
    rw [en_cell _ _ (by norm_num),show (2:ℝ)-1=1 by norm_num]
    simp only [Real.rpow_one]
    exact (R.mono (g := fun _ => u*exp (-t)) he).trans_eq (R.const _)
  have hlog := log_le_log hp hs
  rw [log_mul hu.ne' (exp_pos _).ne',log_exp] at hlog
  linarith

end
end Astra.Stationary
