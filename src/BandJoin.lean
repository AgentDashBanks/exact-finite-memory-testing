import BandProof
import FeeCover
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck.Small
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

variable {o : Info} {l u : ℕ}
open Shift

lemma local_cond (a' : Ready (o.r.data k) k x)
    (lo : (l:ℝ) ≤ 8192*x) (hi : 8192*x ≤ (u:ℝ))
    (check : every (localOK o k l u) k = true) :
    Conditions x k (12*(k+1)) (fun j => hv o j.val) := by
  intro j hj
  have b' := every_ok check hj
  simp only [localOK,Bool.and_eq_true,decide_eq_true_eq] at b'
  obtain ⟨⟨⟨⟨upper,pos⟩,nn⟩,hp⟩,lb⟩ := b'
  have e : entry (weight o k x) j.val = weight o k x j := entry_at _ _
  have w' := valW a' hj
  rw [e] at w'
  simp only [weight,scaled,if_pos hj] at w'
  have hd : Holds (allow o k j.val) (allowance x k j (hv o j.val)) := by
    have r := valueH (o:=o) (i:=j.val)
    have q := r.mul r
    have y := (((one.add r).add (q.div (point 2) (const_pos (by decide)))).add
      ((q.mul r).div (point 6) (const_pos (by decide)))).div (sb a'.fit (j.val+1)) pos
    simpa only [allowance, Nat.cast_ofNat, S, pow_succ, pow_zero,one_mul] using y
  have ld : (↑(allow o k j.val).lo.toNat : ℝ) ≤ (D:ℝ)*allowance x k j (hv o j.val) := by
    have nz : 0 ≤ (allow o k j.val).lo := of_decide_eq_true nn
    rw [mul_comm,←Int.cast_natCast,Int.toNat_of_nonneg nz]
    exact hd.1
  refine ⟨by unfold hv;positivity,?_,Pin.sound lo hi a'.xp hj ld hp,?_⟩
  · unfold hv
    have h : (pct o j.val:ℝ) < 300 := by exact_mod_cast upper
    linarith
  have c : Holds (((o.r.data k).A j.val).div ((o.r.data k).m k)) (coeff k x k j) := by
    simp only [coeff,raw,if_pos hj]
    exact (ta a'.fit j.val).div (mat a'.fit) a'.mp
  have t := (((valueLam (o:=o) (i:=j.val)).sub
    ((a'.fit.2.2.1.smul (j.val+1)).div (point 3) (const_pos (by decide)))).mul c).sub w'
  have z := sub_nonneg.mp (t.nn lb)
  norm_num only [Nat.cast_ofNat] at z
  simpa only [len,Nat.cast_succ,mul_comm (dg x k)] using z

theorem certificate (hk : 4 ≤ k) (kh : k ≤ 10)
    (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1)
    (e : Cell k l u) (a : (l:ℝ) ≤ 8192*x) (b : 8192*x ≤ (u:ℝ)) :
    Certificate x k := by
  obtain ⟨o,h⟩ := e
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ini,mp⟩,np⟩,gd⟩,local'⟩,ok⟩ := h
  have xp : 0 < x := (Nat.cast_pos.mpr (by omega : 0 < k)).trans_le lo
  have kp : 0 < k := by omega
  have rd : Ready (o.r.data k) k x := ⟨small_fit kp a b (r:=o.r) ini,xp,kp,mp,np,gd⟩
  have cond := local_cond rd a b local'
  refine ⟨12*(k+1),weight o k x,?_,?_,Fee.costs hk (by omega) lo hi,
    variable_weights xp kp cond,Or.inr ?_⟩
  · intro j
    unfold weight scaled
    split
    · rename_i jt
      have h := (cond j jt).2.1
      exact mul_nonneg (by linarith) (div_nonneg (raw_pos xp (by omega) _) (moment_pos xp (Nat.succ_pos k) k).le)
    exact le_rfl
  · have z : (0 : Fin (k+1)).val < k := by simpa using kp
    have h := (cond 0 z).2.1
    rw [weight,scaled,if_pos z]
    exact mul_pos (by linarith) (div_pos (by simp [raw]) (moment_pos xp (Nat.succ_pos k) k))
  apply Arc.checked xp kp (by simp [weight,scaled]) _ _ ok
  · intro i ik
    exact rd.fit.2.2.1.mul (valRho rd ik)
  intro i ik
  have z : Holds (pt 0) 0 := by simpa using point 0
  exact z.sub (((valueFee (k:=k) a b).mul (valW rd ik)).smul (2*(k+1)^2))

theorem of_cover (hk : 4 ≤ k) (kh : k ≤ 10) (l : (k:ℝ) ≤ x) (h : x < (k:ℝ)+1)
    (c : Cover k (8192*k) (8192*(k+1))) : Certificate x k := by
  have xp : 0<x := (Nat.cast_pos.mpr (by omega : 0 < k)).trans_le l
  have lo : 8192*k ≤ ⌊8192*x⌋₊ := Nat.le_floor (by push_cast;linarith)
  have up : ⌊8192*x⌋₊ < 8192*(k+1) := (Nat.floor_lt (by positivity)).mpr (by push_cast;linarith)
  obtain ⟨b,d,lb,ud,r⟩ := c _ lo up
  have a' : (b:ℝ) ≤ 8192*x := (Nat.cast_le.mpr lb).trans (Nat.floor_le (by positivity))
  have b' : 8192*x ≤ (d:ℝ) := by
    have e := Nat.cast_le (α:=ℝ) |>.mpr ud
    push_cast at e
    exact (Nat.lt_floor_add_one _).le.trans e
  exact certificate hk kh l h.le r a' b'

#print axioms of_cover
end SharpT.Frontier.Nine.Ordering.Support.BandCheck.Small
