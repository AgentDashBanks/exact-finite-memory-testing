import FeeLong
import FeeBounds
import FeeWide
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
open Real Grade AnyWindow Packed Shift
set_option maxHeartbeats 4000000
variable {k j v d b m r t e l u w h : ℕ} {x : ℝ}

open Middle
lemma wide (hk : 7 ≤ k) (kh : k ≤ 59) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    Four x k (12*(k+1)) := by
  have kp : 0 < k := by omega
  have xp := (Nat.cast_pos.mpr kp).trans_le lo
  obtain ⟨a,z,p,h,g,c⟩ := all_wide k hk kh
  have f : (a:ℝ)*(k+1)*(k+2) ≤ 2*(D:ℝ) := by exact_mod_cast h
  have y : 2*(D:ℝ) ≤ (z:ℝ)*k*(k+1) := by exact_mod_cast g
  have dp := Dpos
  obtain ⟨ml,mu⟩ := root_gap kp lo hi
  apply prove (by omega) kh xp (by push_cast;linarith) (by push_cast;linarith) p _ _ c
  · rw [div_le_iff₀ dp]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(k+1)*(k+2))
    linarith only [f,mul_le_mul_of_nonneg_right ml dp.le]
  rw [le_div_iff₀ dp]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(k:ℝ)*(k+1))
  linarith only [y,mul_le_mul_of_nonneg_right mu dp.le]

lemma narrow {a z : ℕ} (hk : 4 ≤ k) (kh : k ≤ 59) (lp : 0 < l)
    (lo : (l:ℝ) ≤ 4*x) (hi : 4*x ≤ (u:ℝ)) (ap : 0 < a)
    (g : Bounds k l u a z) (c : Hit k l u a z) : Four x k (12*(k+1)) := by
  have kp : 0 < k := by omega
  have p : (0:ℝ)<l := Nat.cast_pos.mpr lp
  have xp : 0 < x := by linarith
  apply prove hk kh xp lo hi ap _ _ c
  · exact g.1.trans (gap_mono kp (by positivity) (by linarith))
  exact (gap_mono kp xp (by linarith)).trans g.2

theorem all_four (hk : 4 ≤ k) (kh : k ≤ 59) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    Four x k (12*(k+1)) := by
  by_cases t : 7 ≤ k
  · exact wide t kh lo hi
  interval_cases k <;> norm_num at lo hi
  · by_cases a : 4*x ≤ 17
    · exact narrow (by decide) (by decide) (by decide) (by norm_num;linarith) (by norm_num;linarith) (by decide) box4x16 fee4x16
    by_cases b : 4*x ≤ 18
    · exact narrow (by decide) (by decide) (by decide) (by norm_num;linarith) (by norm_num;linarith) (by decide) box4x17 fee4x17
    exact narrow (by decide) (by decide) (by decide) (by norm_num;linarith) (by norm_num;linarith) (by decide) box4x18 fee4x18
  · by_cases a : 4*x ≤ 22
    · exact narrow (by decide) (by decide) (by decide) (by norm_num;linarith) (by norm_num;linarith) (by decide) box5x20 fee5x20
    exact narrow (by decide) (by decide) (by decide) (by norm_num;linarith) (by norm_num;linarith) (by decide) box5x22 fee5x22
  exact narrow (by decide) (by decide) (by decide) (by norm_num;linarith) (by norm_num;linarith) (by decide) box6x24 fee6x24

theorem costs (hk : 4 ≤ k) (kh : k ≤ 59) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    CostRows x k (12*(k+1)) :=
  four_costs hk lo (all_four hk kh lo hi)

#print axioms costs
#check costs
end SharpT.Frontier.Nine.Ordering.Support.Fee
