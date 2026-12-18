import Renyi.XTrace

/-! # Exact polynomial certificate for a range of biases -/
open Finset Real
open scoped Classical
namespace Astra.Dyad
open Square Orders
noncomputable section

namespace Cert
open Astra.Dyad.Path

def q (x : ℝ) :=
  102400*x^11 - 120832*x^10 - 165376*x^9 + 195840*x^8 + 124032*x^7 - 128416*x^6 - 21024*x^5 -
    51632*x^4 + 105920*x^3 + 626*x^2 + 479303*x + 1035365

def h (x : ℝ) :=
  43584*x^6 - 122808*x^4 + 318012*x^2 + 2873427

def a (x : ℝ) :=
  809129525025215*x^11 + 4353069637522*x^10 - 2219199029511352*x^9 - 6839011126373*x^8 +
    2211559813279384*x^7 + 1280246918216*x^6 - 962657635694376*x^5 + 1728831336245*x^4 +
    170439764004479*x^3 - 619506242670*x^2 - 8109122507489*x - 18703572334

def b (x : ℝ) :=
  809103606250127*x^10 + 4414378372427*x^9 - 1814671019138128*x^8 - 4661683699836*x^7 +
    1405355115743057*x^6 - 449189651749*x^5 - 436290450540194*x^4 + 1276843206748*x^3 +
    46009100246340*x^2 - 1518232935*x - 973969876603

def rem (x : ℝ) :=
  1173008101719904*x^22 + 51766563861998*x^21 - 3870861905149436*x^20 - 114309165358236*x^19 +
    4717709962683489*x^18 - 850615693718264*x^17 - 3159397383944153*x^16 + 3293288903800030*x^15 +
    3648941549440237*x^14 - 3634757412392272*x^13 - 4658693907197008*x^12 - 535833319222500*x^11 +
    1798267505533575*x^10 + 4223129802500222*x^9 + 1384341683917903*x^8 - 3456169291880158*x^7 -
    1389266336809249*x^6 + 1180482980637700*x^5 + 392457698730603*x^4 - 164542926853790*x^3 -
    35376853897257*x^2 + 6311061541738*x + 30570336860862105472835

lemma pw {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : -1 ≤ x^n ∧ x^n ≤ 1 := by
  apply abs_le.mp
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg x) hx

lemma h_one {x : ℝ} (hx : |x| ≤ 1) : 1 ≤ h x := by
  unfold h
  linarith only [(pw hx 2).1, (pw hx 4).2, (pw hx 6).1]

lemma rem_pos {x : ℝ} (hx : |x| ≤ 1) : 0 < rem x := by
  unfold rem
  linarith only [(pw hx 1).1,
    (pw hx 2).2,
    (pw hx 3).2,
    (pw hx 4).1,
    (pw hx 5).1,
    (pw hx 6).2,
    (pw hx 7).2,
    (pw hx 8).1,
    (pw hx 9).1,
    (pw hx 10).1,
    (pw hx 11).2,
    (pw hx 12).2,
    (pw hx 13).2,
    (pw hx 14).1,
    (pw hx 15).1,
    (pw hx 16).2,
    (pw hx 17).2,
    (pw hx 18).1,
    (pw hx 19).2,
    (pw hx 20).2,
    (pw hx 21).1,
    (pw hx 22).1]

/- An integer sum-of-squares certificate on the interval [−1,1]. -/
set_option maxHeartbeats 1500000 in
lemma certificate (x : ℝ) :
    199999^2*100000*q x^2 - (51921+48079*x)*100000^2*h x^2 =
      a x^2 + (1-x^2)*b x^2 + rem x := by
  unfold a b h q rem
  ring

lemma check {x : ℝ} (hx : |x| ≤ 1) :
    (51921+48079*x)*100000^2*h x^2 < 199999^2*100000*q x^2 := by
  rw [← sub_pos,certificate]
  exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (mul_nonneg
    (sub_nonneg.mpr (pw hx 2).2) (sq_nonneg _))) (rem_pos hx)

lemma q_pos {x : ℝ} (hx : |x| ≤ 1) : 0 < q x := by
  refine zero_lt_poly (Q := q) (by unfold q; fun_prop) (by norm_num [q]) ?_ hx
  intro y hy
  have h0 : 0 ≤ 51921+48079*y := by linarith [(abs_le.mp hy).1]
  have hh := lt_of_le_of_lt (by positivity : 0 ≤ (51921+48079*y)*100000^2*h y^2) (check hy)
  linarith only [hh]

end Cert

end
end Astra.Dyad
