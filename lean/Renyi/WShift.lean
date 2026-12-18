import Renyi.WOffset

/-! # Limits of disjoint shifts in two embeddings -/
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

def LimitShift (A : Alphabet α) (β : ℝ) (g : ℝ →+ ℂ) (w : ℝ) (b : ℂ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ n, Shift A β n (v n)) ∧ Tendsto v atTop (𝓝 w) ∧
    Tendsto (fun n => g (v n)) atTop (𝓝 b)

def Bound (A : Alphabet α) (β δ M : ℝ) (g : ℝ →+ ℂ) (x : ℝ) (y : ℂ) : Prop :=
  ∀ t : ℝ, Offset A β t → |t+x| < δ → ‖g t+y‖ ≤ M

lemma limitShift_exists (h : ∀ ρ : ℝ, 0 < ρ → ¬Gap A β ρ) (hb : 1 < β)
    (hd : 0 < δ) (hg : ∀ x, g (β*x) = z*g x) (hm : Bound A β δ M g 0 0) :
    ∃ w b, 0 < w ∧ w < δ ∧ LimitShift A β g w b ∧ LimitShift A β g (β*w) (z*b) := by
  have hp : 0 < β := by linarith
  have hc : 0 < δ/2/β := by positivity
  choose v hl hr hv hv' using padded_shifts h hb (half_pos hd)
  let seq (n : ℕ) := (v n,g (v n))
  have hf (n) : seq n ∈ Set.Icc (δ/2/β) (δ/2) ×ˢ closedBall (0:ℂ) M := by
    refine ⟨⟨(hl n).le,hr n⟩,?_⟩
    rw [mem_closedBall,dist_zero_right]
    have hh := hm _ (hv n).mem (by rw [add_zero,abs_of_pos (hc.trans (hl n))];linarith [hr n])
    simpa only [add_zero] using hh
  obtain ⟨⟨w,b⟩,⟨hw,_⟩,φ,hφ,ht⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).tendsto_subseq hf
  have h1 : Tendsto (fun n => v (φ n)) atTop (𝓝 w) := ht.fst_nhds
  have h2 : Tendsto (fun n => g (v (φ n))) atTop (𝓝 b) := ht.snd_nhds
  have trim (n s) (ho : Shift A β (φ n) s) : Shift A β n s :=
    fun l hnl => ho l (hnl.trans (hφ.id_le n))
  refine ⟨w,b,hc.trans_le hw.1,hw.2.trans_lt (by linarith),
    ⟨_,fun n => trim n _ (hv (φ n)),h1,h2⟩,
    fun n => β*v (φ n),fun n => trim n _ (hv' (φ n)),tendsto_const_nhds.mul h1,?_⟩
  simp_rw [hg]
  exact tendsto_const_nhds.mul h2

lemma LimitShift.neg (h : LimitShift A β g w b) : LimitShift A β g (-w) (-b) := by
  obtain ⟨v,hv,h1,h2⟩ := h
  exact ⟨fun n => -v n,fun n => (hv n).neg,h1.neg,by simpa only [map_neg] using h2.neg⟩

lemma Bound.add (hx : Bound A β δ M g x y) (h : LimitShift A β g w b) :
    Bound A β δ M g (x+w) (y+b) := by
  obtain ⟨v,hv,h1,h2⟩ := h
  rintro t ⟨m,hm⟩ ht
  have hlim : Tendsto (fun n => |t+(x+v n)|) atTop (𝓝 |t+(x+w)|) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.add h1)).abs
  refine le_of_tendsto (f := fun n => ‖g t + (y+g (v n))‖)
    (tendsto_const_nhds.add (tendsto_const_nhds.add h2)).norm ?_
  filter_upwards [eventually_ge_atTop m,hlim.eventually (gt_mem_nhds ht)] with n hn ht'
  rw [add_comm y,← add_assoc,← map_add]
  apply hx _ (hv n m hn _ hm)
  rwa [add_assoc,add_comm (v n)]

lemma Bound.zadd (hx : Bound A β δ M g x y) (h : LimitShift A β g w b) (k : ℤ) :
    Bound A β δ M g (x+k*w) (y+k*b) := by
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ k ih =>
    push_cast
    rw [add_mul,add_mul,one_mul,one_mul,← add_assoc,← add_assoc]
    exact ih.add h
  | pred k ih =>
    push_cast
    rw [sub_mul,sub_mul,one_mul,one_mul,sub_eq_add_neg,sub_eq_add_neg,← add_assoc,← add_assoc]
    exact ih.add h.neg

end
end Astra.Spacing
