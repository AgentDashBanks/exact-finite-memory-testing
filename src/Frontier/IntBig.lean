import Frontier.IntCarry
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {loss : ℕ → ℝ} {w : Word}
lemma bigLaw (hm : 4≤m) (hp : 0<x) (bp : 0≤B) (pp : 0≤P)
    (ln : ∀ s, 0≤loss s)
    (valid : ∀ s : ℕ, 0<s → age m P B loss s 0 + fine m (min s (m+2)) B ≤
       row (m+1) x (min s (m+2)))
    (hw : Lad w) (live : Live w n) :
    debit w (rate m P B loss) n - B ≤ energy (m+1) x w n := by
  have main (i : ℕ) (hi : i≤n) : carry m P B loss w i ≤ energy (m+1) x w i := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      cases i with
      | zero => simp [carry,energy]
      | succ i =>
        let t := min (w (i+1)) (m+2)
        have p := live (i+1) (by omega) hi
        have tp : 0<t := by unfold t;omega
        have a := jensen hp hw (live_le live hi) tp (min_le_left _ _) (m+1)
        have c := carry_step hm (min_le_right (w (i+1)) (m+2)) bp pp ln w i
        have v := sum_le_sum (s:=range t) fun j _ => ih (i-j) (by omega) (by omega)
        have l : (0:ℝ)<t := by positivity
        apply le_of_mul_le_mul_left _ l
        unfold t at *
        linarith only [a,c,v,mul_le_mul_of_nonneg_left (valid _ p) l.le]
  apply le_trans _ (main n le_rfl)
  cases n with
  | zero => simpa [debit,carry] using bp
  | succ n =>
    rw [debit_next,carry,sum_range_succ,Nat.add_sub_cancel,tsub_self]
    have e : debit w (rate m P B loss) n ≤
        ∑ r ∈ range n, age m P B loss (w (r+1)) (n-r) := by
      apply sum_le_sum
      intro r hr
      have := mem_range.mp hr
      unfold rate age
      split_ifs <;> first | exact le_rfl | omega | linarith only [mul_le_mul_of_nonneg_left (hthalf hm (by omega : 0<n-r)) bp]
    have q : rate m P B loss (w (n+1)) - B ≤ age m P B loss (w (n+1)) 0 := by
      simp only [rate,age,ht,min_eq_left (Nat.zero_le m),H,if_true]
      split_ifs <;> nlinarith [show (0:ℝ)≤m by positivity]
    linarith only [e,q]

def fees (m : ℕ) (x B : ℝ) (s : ℕ) := max 0 (fine m s B - row (m+1) x s)
lemma feesValid (hm : 4≤m)
    (hb : -row (m+1) x m ≤ B) (hP : ((m:ℝ)+2)*P ≤ row (m+1) x (m+2))
    (s : ℕ) (hs : 0<s) :
    age m P B (fees m x B) s 0 + fine m (min s (m+2)) B ≤ row (m+1) x (min s (m+2)) := by
  by_cases e : s=m
  · subst s; simp [age,ht,H,fine];linarith
  by_cases h : m+1<s
  · simpa [age,e,h,fine,min_eq_right (show m+2≤s by omega)] using hP
  rw [min_eq_left (by omega : s≤m+2),age,if_neg e,if_neg h,fees]
  linarith [le_max_right (0:ℝ) (fine m s B - row (m+1) x s)]

end SharpT.Frontier.Integers
