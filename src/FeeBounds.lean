import SupportCubic
import FeeRaw
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
open Real Grade AnyWindow Packed Middle
set_option maxHeartbeats 6000000
variable {k l u a b : ℕ} {x : ℝ}

def Bounds (k l u a b : ℕ) :=
  (a:ℝ)/D ≤ dg ((l:ℝ)/4) k ∧ dg ((u:ℝ)/4) k ≤ (b:ℝ)/D

lemma below {z T : ℝ} (kp : 0 < k) (zp : 0 < z)
    (tp : 0 ≤ T) (m : mass k T ≤ z) : T ≤ z/L z k :=
  compare_mass kp tp (div_pos zp (lp zp kp)).le (m.trans (power_total zp kp).symm.le)

lemma above {z T : ℝ} (kp : 0 < k) (zp : 0 < z)
    (tp : 0 ≤ T) (m : z ≤ mass k T) : z/L z k ≤ T :=
  compare_mass kp (div_pos zp (lp zp kp)).le tp ((power_total zp kp).le.trans m)

lemma box4x16 : Bounds 4 16 17 76319748327 79303007810 := by
  constructor
  · refine le_trans ?_ (log_gap_bounds (k:=4) (z:=(16:ℝ)/4) (T:=(1000000000000000000:ℝ)/1000000000000000000) (S:=(926519360580774016:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num) (by norm_num))
    · norm_num [D,cubic]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
  · refine (log_gap_top (k:=4) (z:=(17:ℝ)/4) (T:=(1024397467041138382:ℝ)/1000000000000000000) (S:=(946307671682714501:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num)).trans ?_
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · norm_num [D,cubic]

lemma box4x17 : Bounds 4 17 18 79291415026 82124827683 := by
  constructor
  · refine le_trans ?_ (log_gap_bounds (k:=4) (z:=(17:ℝ)/4) (T:=(1024397467041138381:ℝ)/1000000000000000000) (S:=(946307671682714502:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num) (by norm_num))
    · norm_num [D,cubic]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
  · refine (log_gap_top (k:=4) (z:=(18:ℝ)/4) (T:=(1047672631395657673:ℝ)/1000000000000000000) (S:=(965083055351313734:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num)).trans ?_
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · norm_num [D,cubic]

lemma box4x18 : Bounds 4 18 20 82111419121 87368068563 := by
  constructor
  · refine le_trans ?_ (log_gap_bounds (k:=4) (z:=(18:ℝ)/4) (T:=(1047672631395657672:ℝ)/1000000000000000000) (S:=(965083055351313735:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num) (by norm_num))
    · norm_num [D,cubic]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
  · refine (log_gap_top (k:=4) (z:=(20:ℝ)/4) (T:=(1091280623309439143:ℝ)/1000000000000000000) (S:=(1000000000000000000:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num)).trans ?_
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · norm_num [D,cubic]

lemma box5x20 : Bounds 5 20 22 53273267703 56566700802 := by
  constructor
  · refine le_trans ?_ (log_gap_bounds (k:=5) (z:=(20:ℝ)/4) (T:=(1000000000000000000:ℝ)/1000000000000000000) (S:=(948120797300078267:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num) (by norm_num))
    · norm_num [D,cubic]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
  · refine (log_gap_top (k:=5) (z:=(22:ℝ)/4) (T:=(1031940103525168583:ℝ)/1000000000000000000) (S:=(975189629851086599:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num)).trans ?_
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · norm_num [D,cubic]

lemma box5x22 : Bounds 5 22 24 56563833576 59594451072 := by
  constructor
  · refine le_trans ?_ (log_gap_bounds (k:=5) (z:=(22:ℝ)/4) (T:=(1031940103525168582:ℝ)/1000000000000000000) (S:=(975189629851086600:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num) (by norm_num))
    · norm_num [D,cubic]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
  · refine (log_gap_top (k:=5) (z:=(24:ℝ)/4) (T:=(1061402411536525202:ℝ)/1000000000000000000) (S:=(1000000000000000000:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num)).trans ?_
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · norm_num [D,cubic]

lemma box6x24 : Bounds 6 24 28 39309783362 43264532087 := by
  constructor
  · refine le_trans ?_ (log_gap_bounds (k:=6) (z:=(24:ℝ)/4) (T:=(1000000000000000000:ℝ)/1000000000000000000) (S:=(961452801644378728:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num) (by norm_num))
    · norm_num [D,cubic]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
  · refine (log_gap_top (k:=6) (z:=(28:ℝ)/4) (T:=(1044213122931860126:ℝ)/1000000000000000000) (S:=(1000000000000000000:ℝ)/1000000000000000000) (by decide) (by norm_num) ?_ ?_ (by norm_num)).trans ?_
    · apply above (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · apply below (by decide) (by norm_num) (by norm_num)
      norm_num [mass,Finset.sum_range_succ]
    · norm_num [D,cubic]
end SharpT.Frontier.Nine.Ordering.Support.Fee
