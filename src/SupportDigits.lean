import SupportMonotone
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def scale18 : ℕ := 10^18

def digitMass (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => m*(scale18^n + digitMass m n)

def testRoot (k u m : ℕ) : Bool :=
  decide (0 < m ∧ 8192*digitMass m k ≤ u*scale18^k ∧
    u*scale18^k ≤ 8192*digitMass (m+1) k)

def probe (a : ℕ) : ℝ := (a:ℝ)/scale18

def testCell (data i : ℕ) : Bool :=
  if i < 756 then
    testRoot (index i) (cut i) (Packed.fieldAt data 61 (4*i)) &&
    testRoot (index i) (cut (i+1)) (Packed.fieldAt data 61 (4*i+1)) &&
    testRoot (index i+1) (cut i) (Packed.fieldAt data 61 (4*i+2)) &&
    testRoot (index i+1) (cut (i+1)) (Packed.fieldAt data 61 (4*i+3))
  else true

lemma digitMass_eq (m k : ℕ) :
    (digitMass m k:ℝ) = (scale18:ℝ)^k*mass k (probe m) := by
  have p : (scale18:ℝ) ≠ 0 := by norm_num [scale18]
  induction k with
  | zero => simp [digitMass,mass]
  | succ k ih =>
    rw [digitMass,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,ih,mass,mass,sum_range_succ']
    simp only [zero_add,pow_one,pow_succ (probe m) (_+1),←sum_mul]
    rw [pow_succ]
    unfold probe
    field_simp
    <;> ring

lemma testRoot_sound {k u m : ℕ} (kp : 0 < k) (up : 0 < u) (pass : testRoot k u m = true) :
    let v := (u:ℝ)/8192
    probe m ≤ v/L v k ∧ v/L v k ≤ probe (m+1) := by
  have sp : (0:ℝ) < scale18 := by norm_num [scale18]
  rw [testRoot,decide_eq_true_eq] at pass
  let v := (u:ℝ)/8192
  have vp : 0 < v := by unfold v;positivity
  have e : mass k (v/L v k) = v := power_total vp kp
  have p : 0 < v/L v k := div_pos vp (lp vp kp)
  have a : 8192*(digitMass m k:ℝ) ≤ (u:ℝ)*scale18^k := by exact_mod_cast pass.2.1
  have b : (u:ℝ)*scale18^k ≤ 8192*(digitMass (m+1) k:ℝ) := by exact_mod_cast pass.2.2
  rw [digitMass_eq] at a b
  constructor
  · apply compare_mass kp (by unfold probe;positivity) p.le
    rw [e]
    apply le_of_mul_le_mul_left _ (pow_pos sp k)
    unfold v
    linarith only [a]
  apply compare_mass kp p.le (by unfold probe;positivity)
  rw [e]
  apply le_of_mul_le_mul_left _ (pow_pos sp k)
  unfold v
  linarith only [b]

end SharpT.Frontier.Nine.Ordering.Support.Middle
