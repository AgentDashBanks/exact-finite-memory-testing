import Frontier.IntHeight
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


def age (m : ℕ) (P B : ℝ) (loss : ℕ → ℝ) (s d : ℕ) : ℝ :=
  if s=m then -B*ht m d
  else if m+1<s then (if d=0 then (m+2:ℝ)*P else P)
  else -loss s

def cut (m t d : ℕ) : ℝ := if t<m ∧ d≤t then 1 else 0

lemma hstep (hm : 4≤m) (hd : 0<d) (t : ℕ) :
    (∑ j ∈ range t, if j<d then ht m (d-1-j) else 0)
    ≤ t*ht m d + cut m t d := by
  by_cases l : d≤t
  · rw [←sum_subset (s₁:=range d) (range_mono l) (by
      intro i _ h; rw [if_neg (by simpa using h : ¬ i<d)])]
    rw [sum_congr rfl (fun j hj => if_pos (mem_range.mp hj)),sum_range_reflect,htsum hm hd]
    unfold cut
    split
    · rename_i h
      rw [max_eq_right (by omega : d ≤ m)]
      have a : (m:ℝ)*ht m d ≤ (t:ℝ)*ht m d+1 := by
        have q := htsum hm hd
        rw [max_eq_right (by omega : d≤m)] at q
        have z : ∑ r ∈ range d, ht m r ≤ 1+(t:ℝ)*ht m d := by
          cases d with
          | zero => omega
          | succ d =>
            rw [sum_range_succ',show ht m 0=1 by simp [ht,H],add_comm]
            apply add_le_add le_rfl
            apply le_trans (b:=∑ _i ∈ range d, ht m (d+1))
            · exact sum_le_sum fun i hi => htmono (by omega) (by omega) (by have := mem_range.mp hi;omega)
            simp only [sum_const,card_range,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show d≤t by omega)) (hpos _ _)
        linarith only [q,z]
      exact a
    · push_cast
      have g : (max (d:ℝ) m) ≤ t := by exact_mod_cast (show max d m ≤ t by omega)
      simpa using mul_le_mul_of_nonneg_right g (show 0≤ht m d from hpos _ _)
  · rw [cut,if_neg (by tauto : ¬(t<m ∧ d≤t)),add_zero]
    apply le_trans (b:=∑ _j ∈ range t, ht m d)
    · apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      rw [if_pos (by omega : j<d)]
      exact htmono (by omega) (by omega) (by omega)
    simp

variable {loss : ℕ → ℝ}

lemma age_step (hm : 4≤m) (hd : 0<d) (th : t≤m+2) (bp : 0≤B) (pp : 0≤P)
    (ln : ∀ s, 0≤loss s) (s : ℕ) :
    t*age m P B loss s d - B*cut m t d ≤
    ∑ j ∈ range t, if j<d then age m P B loss s (d-1-j) else 0 := by
  have c : 0≤B*cut m t d := mul_nonneg bp (by unfold cut;split <;> norm_num)
  unfold age
  by_cases e : s=m
  · simp only [if_pos e,←mul_ite_zero,←mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hstep hm hd t) bp]
  simp only [if_neg e]
  by_cases l : m+1<s
  · simp only [if_pos l,if_neg hd.ne']
    by_cases h : d≤t
    · have hi : d-1 ∈ range t := mem_range.mpr (by omega)
      have a := single_le_sum (f:=fun j => if j<d then (if d-1-j=0 then ((m:ℝ)+2)*P else P) else 0)
        (fun j _ => by dsimp only;split_ifs <;> positivity) hi
      dsimp only at a
      rw [if_pos (show d-1<d by omega),tsub_self,if_pos rfl] at a
      have z : (t:ℝ) ≤ m+2 := by exact_mod_cast th
      exact (sub_le_self _ c).trans ((mul_le_mul_of_nonneg_right z pp).trans a)
    have f (j : ℕ) (hj : j ∈ range t) : (if j<d then (if d-1-j=0 then ((m:ℝ)+2)*P else P) else 0)=P := by
      have := mem_range.mp hj
      rw [if_pos (by omega : j<d),if_neg (by omega : d-1-j≠0)]
    rw [sum_congr rfl f,sum_const,card_range,nsmul_eq_mul]
    exact sub_le_self _ c
  simp only [if_neg l]
  apply (sub_le_self _ c).trans
  rw [←nsmul_eq_mul,←card_range t,←sum_const,card_range]
  apply sum_le_sum; intro i _; split <;> linarith [ln s]

end SharpT.Frontier.Integers
