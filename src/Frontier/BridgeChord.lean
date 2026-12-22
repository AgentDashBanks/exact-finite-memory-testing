import Frontier.BridgeBoxes
import Frontier.BridgeLog
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

lemma rational_log {u r y : ℕ} (test : decide (scale^64*u ≤ cube y^64*r) = true)
    {a b : ℝ} (pa : 0 < a) (pb : 0 < b) (p : a ≤ val u) (q : val r ≤ b) :
    log a - log b ≤ unbias y := by
  have h : (scale:ℝ)^64*u ≤ (cube y:ℝ)^64*r := by
    exact_mod_cast (of_decide_eq_true test)
  have k := reduce_pow (y:=y) (Nat.cast_nonneg r) h
  have z : val u ≤ exp (unbias y)*val r := by
    unfold val; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right k dp.le
  have t := log_le_log pa (p.trans (z.trans (mul_le_mul_of_nonneg_left q (exp_pos _).le)))
  rw [log_mul (exp_pos _).ne' pb.ne',log_exp] at t
  linarith
lemma root_bounds {s : Side} {l h : Box} (e : Inside l h s) :
    val l.r ≤ R s.v ∧ R s.v ≤ val h.r ∧ val l.u ≤ U s.v ∧ U s.v ≤ val h.u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,_⟩ := e
  exact ⟨a,b,c,d⟩
lemma beta_bounds {x : ℝ} (a : 2 ≤ x) (b : x ≤ 2.000004) :
    val 316125000 ≤ chord x ∧ chord x ≤ val 316149000 := by
  have xp : 0 < x := by linarith
  have zp := inv_pos.mpr xp
  obtain ⟨l,r⟩ := Two.boxes a b (by linarith)
  obtain ⟨i,j,k,m⟩ := root_bounds l
  obtain ⟨o,p,q,t⟩ := root_bounds r
  have fh := rational_log (y:=4066408060) (u:=1459819783) (r:=1366024826)
    (by decide +kernel) (Upos zp) (R_pos zp) m i
  have fl := rational_log (y:=3933592937) (u:=1366025404) (r:=1459818955)
    (by decide +kernel) (R_pos zp) (Upos zp) j k
  have gh := rational_log (y:=4210060804) (u:=2467506141) (r:=2000000000)
    (by decide +kernel) (Upos xp) (R_pos xp) t o
  have gl := rational_log (y:=3789940796) (u:=2000001334) (r:=2467503857)
    (by decide +kernel) (R_pos xp) (Upos xp) p q
  unfold chord f g
  rw [le_div_iff₀ (gap_pos xp),div_le_iff₀ (gap_pos xp)]
  norm_num [unbias,val,D] at fl fh gh gl ⊢
  constructor <;> linarith only [fl,fh,gh,gl]

end SharpT.Frontier.Nine.Bridge
