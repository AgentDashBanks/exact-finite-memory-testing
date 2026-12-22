import BandModel
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {boxA : Box}

variable {u : Data}

lemma pow_ok (h : Holds boxA x) (i : ℕ) : Holds (Data.pow boxA i) (x^i) := by
  induction i with
  | zero => rw [pow_zero];exact one
  | succ i ih => rw [pow_succ];exact ih.mul h

lemma ta (f : Fit u k x) (i : ℕ) : Holds (u.A i) (T k x^i) := pow_ok f.1 i
lemma sb (f : Fit u k x) (i : ℕ) : Holds (u.B i) (S k x^i) := pow_ok f.2.1 i

lemma js (f : Fit u k x) (i : ℕ) :
    Holds (u.J i) ((T k x^i-S k x^i)/dg x k) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,sub_self,zero_div];simpa using point 0
  | succ i ih =>
    have t : Holds u.t (T k x) := f.1
    have z : Holds u.z ((T k x-S k x)/dg x k) := f.2.2.2.1
    rw [Data.J]
    convert (t.mul ih).add (z.mul (sb f i)) using 1
    rw [pow_succ,pow_succ];ring

lemma mat (f : Fit u k x) : Holds (u.m k) (M k x) := by
  rw [mm]
  exact sum_box (fun i _ => by simpa only [Nat.cast_succ] using (ta f i).smul (i+1))
lemma natm (f : Fit u k x) : Holds (u.n k) (N k x) := by
  rw [nn]
  exact sum_box (fun i _ => by simpa only [Nat.cast_succ] using (sb f i).smul (i+1))

structure Ready (u : Data) (k : ℕ) (x : ℝ) : Prop where
  fit : Fit u k x
  xp : 0 < x
  kp : 0 < k
  mp : (u.m k).pos = true
  np : (u.n k).pos = true
  gd : u.d.pos = true
namespace Ready
variable (a : Ready u k x)
include a

lemma valV : Holds (u.V k) (V k x) := by
  rw [v_eq]
  exact ((((sb a.fit k).smul (k+1)).div a.fit.2.2.1 a.gd).sub
    (sum_box fun i _ => (js a.fit i).smul (i+1))).div (mat a.fit) a.mp

lemma valL : Holds (u.L k) (C k x (Fin.last k)) := by
  rw [last]
  exact ((sb a.fit k).div (natm a.fit) a.np).div a.fit.2.2.1 a.gd

lemma valW (h : i < k) : Holds (u.W k i) (entry (W k x) i) := by
  rw [ww h]
  exact (a.fit.2.2.2.2.mul (sb a.fit i)).div (natm a.fit) a.np

lemma valP (h : i < k) : Holds (u.P k i) (P k x i) := by
  rw [p_eq a.xp a.kp h]
  exact (((js a.fit i).add ((ta a.fit i).mul a.valV)).sub
    (((sb a.fit i).smul (i+1)).mul a.fit.2.2.2.2)).div (natm a.fit) a.np

lemma valDelta (h : i+1 < k) :
    Holds (u.delta k i) (P k x (i+1)-P k x i) := by
  rw [delta_eq a.xp a.kp h]
  exact ((a.fit.1.sub one).mul (a.valP (by omega : i<k))).add
    (((sb a.fit i).div (natm a.fit) a.np).mul (a.fit.2.2.2.1.add
      (a.fit.2.2.2.2.mul (((a.fit.1.sub a.fit.2.1).smul (i+1)).sub a.fit.2.1))))

lemma valC : Holds (u.C k) (second (W k x) len) := by
  have z : W k x (Fin.last k) = 0 := by simp [W,Shift.safeWeight]
  have e := entry_sum (W k x) (fun i v => v*((i:ℝ)+1)^2)
  rw [z,zero_mul,add_zero] at e
  unfold second len
  rw [e]
  apply sum_box
  intro i h
  have cast : (↑((i+1:ℕ)^2):ℝ) = ((i:ℝ)+1)^2 := by push_cast <;> ring
  rw [←cast]
  exact (a.valW h).smul ((i+1)^2)

lemma valSig : Holds (u.sigma k) (∑ i,C k x i) := by
  have e := entry_sum (C k x) (fun _ v => v)
  have y : ∑ i,C k x i = C k x (Fin.last k) - ∑ i ∈ range k,P k x i := by
    simp only [P,sum_neg_distrib,sub_neg_eq_add]
    exact e.trans (add_comm _ _)
  rw [y]
  exact a.valL.sub (sum_box fun i h => a.valP h)
end Ready
#print axioms Ready.valDelta
#print axioms Ready.valSig
#print axioms Ready.valC
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
