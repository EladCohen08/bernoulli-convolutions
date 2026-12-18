import Mathlib.NumberTheory.Real.GoldenRatio
import Renyi.FiFour

/-! # Odd and even positions split the exact image into a Cartesian product -/
open Finset Real
open scoped Classical
namespace Astra.Fibres.TestCase
open Square Orders Multifractal Scenery
open scoped goldenRatio
open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section

open Many (val Word)
open Density (dig)
variable {n : ℕ}

open Renyi (atoms)

def pairMap (t : ℝ) (p : ℝ × ℝ) := p.1+t*p.2

lemma cons_value (n : ℕ) (v : Word Bool n) (d : Bool) (t : ℝ) :
    val fair (n+1) t (Fin.cons d v) = dig d + t*val fair n t v := by
  rw [first_digit]
  simp

lemma split_positions (w : Word Bool (2*n)) :
    ∃ u v : Word Bool n, ∀ t : ℝ, val fair (2*n) t w =
      val fair n (t^2) u + t*val fair n (t^2) v := by
  induction n with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun _ => by simp [Many.val]⟩
  | succ n ih =>
    revert w
    rw [Nat.mul_succ]
    intro w
    obtain ⟨u,v,hu⟩ := ih (fun i => w i.succ.succ)
    refine ⟨Fin.cons (w 0) u,Fin.cons (w 1) v,fun t => ?_⟩
    rw [cons_value,cons_value,first_digit,first_digit,hu]
    change dig (w 0) + t*(dig (w 1)+t*_) = _
    ring

lemma weave_positions (u v : Word Bool n) :
    ∃ w : Word Bool (2*n), ∀ t : ℝ, val fair (2*n) t w =
      val fair n (t^2) u + t*val fair n (t^2) v := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun _ => by simp [Many.val]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (fun i => u i.succ) (fun i => v i.succ)
    rw [Nat.mul_succ]
    refine ⟨Fin.cons (u 0) (Fin.cons (v 0) w),fun t => ?_⟩
    rw [cons_value,cons_value,hw,first_digit (n := n) (t^2) u,first_digit (t^2) v]
    ring

def grid (n : ℕ) := (atoms fair φ⁻¹ n) ×ˢ (atoms fair φ⁻¹ n)

lemma lift_grid {p : ℝ × ℝ} (h : p ∈ grid n) :
    ∃ w : Word Bool (2*n), val fair (2*n) l w = pairMap l p ∧
      val fair (2*n) (-l) w = pairMap (-l) p := by
  obtain ⟨a,c⟩ := p
  obtain ⟨ha,hc⟩ := mem_product.mp h
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hc
  obtain ⟨w,hw⟩ := weave_positions u v
  exact ⟨w,by rw [hw,l_sq];rfl,by rw [hw,neg_sq,l_sq];rfl⟩

lemma grid_count (n : ℕ) : population fair l (2*n) = population fair φ⁻¹ n ^ 2 := by
  have he : atoms fair l (2*n) = (grid n).image (pairMap l) := by
    ext x
    constructor
    · intro h
      obtain ⟨w,_,rfl⟩ := mem_image.mp h
      obtain ⟨u,v,hh⟩ := split_positions w
      rw [hh,l_sq]
      exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨mem_image_of_mem _ (mem_univ u),
        mem_image_of_mem _ (mem_univ v)⟩,rfl⟩
    intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨w,hw,_⟩ := lift_grid hp
    exact mem_image.mpr ⟨w,mem_univ _,hw⟩
  have hi : Set.InjOn (pairMap l) (grid n) := by
    intro p hp q hq h
    obtain ⟨u,hu,h1⟩ := lift_grid hp
    obtain ⟨v,hv,h2⟩ := lift_grid hq
    have he' := h1.symm.trans ((reflect_eq (hu.trans (h.trans hv.symm))).trans h2)
    unfold pairMap at h he'
    exact Prod.ext (by linarith) (mul_left_cancel₀ lpos.ne' (by linarith))
  rw [population,population,he,card_image_of_injOn hi,grid,card_product,Nat.cast_mul,sq]

end
end Astra.Fibres.TestCase
