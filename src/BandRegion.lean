import BandSound
import FeeCover
import ShiftJoin
import BandCells11
import BandCells12
import BandCells13
import BandCells14
import BandCells15
import BandCells16
import BandCells17
import BandCells18
import BandCells19
import BandCells20
import BandCells21
import BandCells22
import BandCells23
import BandCells24
import BandCells25
import BandCells26
import BandCells27
import BandCells28
import BandCells29
import BandCells30
import BandCells31
import BandCells32
import BandCells33
import BandCells34
import BandCells35
import BandCells36
import BandCells37
import BandCells38
import BandCells39
import BandCells40
import BandCells41
import BandCells42
import BandCells43
import BandCells44
import BandCells45
import BandCells46
import BandCells47
import BandCells48
import BandCells49
import BandCells50
import BandCells51
import BandCells52
import BandCells53
import BandCells54
import BandCells55
import BandCells56
import BandCells57
import BandCells58
import BandCells59
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

open Filter Topology Middle

theorem all_cover (l : 11 ≤ k) (h : k ≤ 59) : Cover k (8192*k) (8192*(k+1)) := by
  interval_cases k
  · exact cover11
  · exact cover12
  · exact cover13
  · exact cover14
  · exact cover15
  · exact cover16
  · exact cover17
  · exact cover18
  · exact cover19
  · exact cover20
  · exact cover21
  · exact cover22
  · exact cover23
  · exact cover24
  · exact cover25
  · exact cover26
  · exact cover27
  · exact cover28
  · exact cover29
  · exact cover30
  · exact cover31
  · exact cover32
  · exact cover33
  · exact cover34
  · exact cover35
  · exact cover36
  · exact cover37
  · exact cover38
  · exact cover39
  · exact cover40
  · exact cover41
  · exact cover42
  · exact cover43
  · exact cover44
  · exact cover45
  · exact cover46
  · exact cover47
  · exact cover48
  · exact cover49
  · exact cover50
  · exact cover51
  · exact cover52
  · exact cover53
  · exact cover54
  · exact cover55
  · exact cover56
  · exact cover57
  · exact cover58
  · exact cover59

theorem order (hk : 11 ≤ k) (kh : k ≤ 59) (lo : (k:ℝ) ≤ x) (hi : x < (k:ℝ)+1) :
    Shift.Order x k :=
  Fee.ordered hk (of_cover (by omega) lo hi (all_cover hk kh))

theorem tests (hk : 11 ≤ k) (kh : k ≤ 59) (lo : (k:ℝ) ≤ x) (hi : x < (k:ℝ)+1) :
    FiniteTests x k :=
  Shift.local_pass (by omega) kh lo hi.le
    ⟨_, Fee.all_four (by omega) kh lo hi.le,Or.inl ⟨hk,order hk kh lo hi⟩⟩

theorem high {p : ℝ} (l : 11/12 ≤ p) (u : p < 1) :
    exponent p = prediction (p/(1-p)) ⌊p/(1-p)⌋₊ := by
  have den : 0 < 1-p := by linarith
  let x := p/(1-p)
  let k := ⌊x⌋₊
  have a : 11 ≤ x := (le_div_iff₀ den).mpr (by linarith)
  have kp : 11 ≤ k := Nat.le_floor (by norm_num;exact a)
  have lo : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hi : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have hp : 1/2 < p := by linarith
  have odds : x*(1-p) = p := div_mul_cancel₀ p den.ne'
  change exponent p = prediction x k
  by_cases big : 60 ≤ k
  · exact Middle.tail_exact hp u odds big lo hi.le
  exact from_finite hp u odds (by omega : 4 ≤ k) lo hi.le (tests kp (by omega) lo hi)

theorem high_limit {p : ℝ} (l : 11/12 ≤ p) (u : p < 1) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop
      (𝓝 (prediction (p/(1-p)) ⌊p/(1-p)⌋₊)) := by
  rw [←high l u]
  have den : 0 < 1-p := by linarith
  exact machine_limit (by linarith) u (div_mul_cancel₀ p den.ne')
    ((le_div_iff₀ den).mpr (by linarith))

#print axioms all_cover
#print axioms order
#print axioms tests
#print axioms high
#print axioms high_limit
#check high
#check high_limit
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
