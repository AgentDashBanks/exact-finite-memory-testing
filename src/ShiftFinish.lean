import ShiftData
import ShiftResult
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Real Grade AnyWindow Packed
set_option maxHeartbeats 4000000
variable {k j v d b : ℕ} {x : ℝ}

theorem all_hits (k : ℕ) (l : 4 ≤ k) (h : k ≤ 59) : Span k 1 k := by
  interval_cases k
  · exact range4
  · exact range5
  · exact range6
  · exact range7
  · exact range8
  · exact range9
  · exact range10
  · exact range11
  · exact range12
  · exact range13
  · exact range14
  · exact range15
  · exact range16
  · exact range17
  · exact range18
  · exact range19
  · exact range20
  · exact range21
  · exact range22
  · exact range23
  · exact range24
  · exact range25
  · exact range26
  · exact range27
  · exact range28
  · exact range29
  · exact range30
  · exact range31
  · exact range32
  · exact range33
  · exact range34
  · exact range35
  · exact range36
  · exact range37
  · exact range38
  · exact range39
  · exact range40
  · exact range41
  · exact range42
  · exact range43
  · exact range44
  · exact range45
  · exact range46
  · exact range47
  · exact range48
  · exact range49
  · exact range50
  · exact range51
  · exact range52
  · exact range53
  · exact range54
  · exact range55
  · exact range56
  · exact range57
  · exact range58
  · exact range59

theorem rows (hk : 4 ≤ k) (kh : k ≤ 59) (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (hd : 5*k ≤ d) : WeightRows x k d (safeWeight k x) :=
  weights hk kh l u (all_hits k hk kh) hd

theorem fixed_weights (hk : 4 ≤ k) (kh : k ≤ 59) (l : (k:ℝ) ≤ x) (u : x ≤ (k:ℝ)+1)
    (rest : Remaining x k) : FiniteTests x k :=
  sufficient hk kh l u (all_hits k hk kh) rest

end SharpT.Frontier.Nine.Ordering.Support.Shift
