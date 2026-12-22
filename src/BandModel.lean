import BandBase
import FeeDiff
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

open Shift
variable {u : Data}

def T (k : ℕ) (x : ℝ) := x/L x k
def S (k : ℕ) (x : ℝ) := x/L x (k+1)
def M (k : ℕ) (x : ℝ) := moment k x k
def N (k : ℕ) (x : ℝ) := moment k x (k+1)
def q (k : ℕ) := 1-discount k/3
def W (k : ℕ) (x : ℝ) := safeWeight k x
def C (k : ℕ) (x : ℝ) := mixed (W k x) (tiltE k x) len
def P (k : ℕ) (x : ℝ) (i : ℕ) := -entry (C k x) i
def V (k : ℕ) (x : ℝ) := ((N k x-M k x)/dg x k)/M k x

lemma mm : M k x = ∑ i ∈ range k, (T k x)^i*((i:ℝ)+1) := by
  have f := entry_sum (raw k x k) (fun i a => a*((i:ℝ)+1))
  have z : raw k x k (Fin.last k) = 0 := by simp [raw]
  rw [z,zero_mul,add_zero] at f
  unfold M moment len
  rw [f]
  refine sum_congr rfl fun i h => ?_
  have a := mem_range.mp h
  simp only [entry,dif_pos (show i<k+1 by omega),raw,if_pos a,T]

lemma nn : N k x = ∑ i ∈ range (k+1), (S k x)^i*((i:ℝ)+1) := by
  unfold N moment len
  rw [←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp only [raw,if_pos i.isLt,S]

lemma ww (h : i < k) :
    entry (W k x) i = q k * S k x ^ i/N k x := by
  simp only [entry,dif_pos (show i<k+1 by omega),W,safeWeight,if_pos h,coeff,raw,
    if_pos (show i<k+1 by omega),q,S,N,mul_div_assoc]

lemma pp (h : i < k) :
    P k x i = (T k x ^ i/M k x - S k x ^ i/N k x)/dg x k -
      (S k x ^ i/N k x)*q k*((i:ℝ)+1) := by
  simp only [P,entry,dif_pos (show i<k+1 by omega),C,mixed,tiltE,W,safeWeight,len,if_pos h,
    coeff,raw,if_pos (show i<k+1 by omega),M,N,T,S,q]
  ring

lemma last : C k x (Fin.last k) = (S k x ^ k/N k x)/dg x k := by
  simp [C,mixed,W,safeWeight,tiltE,coeff,raw,S,N]

lemma p_eq (xp : 0 < x) (kp : 0 < k) (h : i < k) :
    P k x i = ((T k x ^ i-S k x ^ i)/dg x k + T k x ^ i*V k x -
      (S k x ^ i*(↑(i+1:ℕ):ℝ))*q k)/N k x := by
  have mp : 0 < M k x := moment_pos xp kp k
  have np : 0 < N k x := moment_pos xp (Nat.succ_pos k) k
  have d : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  rw [pp h,V,Nat.cast_succ]
  field_simp
  <;> ring

lemma delta_eq (xp : 0 < x) (kp : 0 < k) (h : i+1 < k) :
    P k x (i+1)-P k x i = (T k x-1)*P k x i +
      S k x^i/N k x*((T k x-S k x)/dg x k + q k*((T k x-S k x)*(↑(i+1:ℕ):ℝ)-S k x)) := by
  have mp : 0 < M k x := moment_pos xp kp k
  have np : 0 < N k x := moment_pos xp (Nat.succ_pos k) k
  have d : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  rw [pp h,pp (show i<k by omega),pow_succ,pow_succ,Nat.cast_succ]
  field_simp
  <;> ring

lemma v_eq : V k x = ((S k x ^ k * (↑(k+1:ℕ):ℝ))/dg x k -
    (∑ i ∈ range k, ((T k x ^ i-S k x ^ i)/dg x k)*(↑(i+1:ℕ):ℝ)))/M k x := by
  unfold V
  congr 1
  rw [mm,nn,sum_range_succ]
  simp only [Nat.cast_succ,div_mul_eq_mul_div,sub_mul,←sum_div, sum_sub_distrib]
  ring
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
