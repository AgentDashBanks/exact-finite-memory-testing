import Frontier.BridgeSuffix
import Frontier.BridgeLog
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

open Packed
def money (h : ℕ) (q : H) := (fieldAt h 64 q.val : ℝ)/((D:ℝ)*D)
lemma amount {p q y z b : ℕ} (h : paid p q y z b=true) :
    unbias y + val b*unbias z ≤ (q:ℝ)/(D*D)-(p:ℝ)/(D*D) := by
  have k : (p:ℝ)+y*D+z*b ≤ (q:ℝ)+4*D*D+4*D*b := by
    unfold paid at h; exact_mod_cast of_decide_eq_true h
  unfold unbias val
  have d := dp
  rw [← sub_div,le_div_iff₀ (mul_pos dp dp)]
  have u (i : ℕ) : ((i:ℝ)/D-4)*D = i-4*D := by rw [sub_mul,div_mul_cancel₀ _ dp.ne']
  rw [add_mul,← mul_assoc ((y:ℝ)/D-4),u,mul_mul_mul_comm ((b:ℝ)/D) _ (D:ℝ),
    div_mul_cancel₀ _ dp.ne',u]
  linarith only [k]

structure Ledger (cfg : Config) (f g h lo hi : ℕ) : Prop where
  test : run (stepOk cfg histories f g) = true
  cash : run (bill cfg histories targets f g h lo hi) = true

def reward (s : Side) (q : V) (m j : ℕ) (r : ℝ) :=
  log (P s j (move s j q)) - log (P s (m%4) q) - log r
structure Params (cfg : Config) (z x : Side) (a b t : ℝ) (lo hi : ℕ) : Prop where
  smallBox : Inside cfg.zL cfg.zH z
  largeBox : Inside cfg.xL cfg.xH x
  pos : 0 < a
  big : 0 < b
  low : val cfg.zBase ≤ a
  high : b ≤ val cfg.xBase
  left : val lo ≤ t
  right : t ≤ val hi
  eq3 : log (U z.v)-log a = t*(log (U x.v)-log b)
  eq2 : cfg.two = true → R z.v = a ∧ R x.v = b

lemma pp (s : Side) (j : ℕ) {q : V} (h : 0 < A q) : 0 < P s j q := h.trans_le (pa _ _ _)
lemma pm (s : Side) (j : ℕ) {q : V} (h : 0 < A q) : 0 < P s j (move s j q) := by
  apply pp
  rw [ma]
  exact add_pos_of_nonneg_of_pos (move s j q).ha h

variable {cfg : Config} {f g h lo hi : ℕ} {z x : Side} {a b t : ℝ}
lemma perfect (p : Params cfg z x a b t lo hi) {m j : ℕ} (zq xq : V)
    (zp : 0 < A zq) (xp : 0 < A xq) (eq : same cfg.two m j = true) :
    reward z zq m j a - t*reward x xq m j b = 0 := by
  simp only [same,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at eq
  unfold reward
  rcases eq with ⟨rfl,k⟩|⟨⟨v,rfl⟩,k⟩
  · rw [k,p3,p3,log_mul (Upos z.vp).ne' (pp z 2 zp).ne',
      log_mul (Upos x.vp).ne' (pp x 2 xp).ne']
    linarith only [p.eq3]
  obtain ⟨r,s⟩ := p.eq2 v
  rw [p2 z zq k,p2 x xq k,log_mul (R_pos z.vp).ne' (pp z _ zp).ne',
    log_mul (R_pos x.vp).ne' (pp x _ xp).ne',r,s]
  ring

theorem local_step (p : Params cfg z x a b t lo hi) (u : Ledger cfg f g h lo hi)
    (q : H) {j : ℕ} (hj : j < 4) (zq xq : V)
    (zp : 0 < A (applyWord z (depth q) (code q) zq))
    (xp : 0 < A (applyWord x (depth q) (code q) xq)) :
    reward z (applyWord z (depth q) (code q) zq) (code q) j a -
    t*reward x (applyWord x (depth q) (code q) xq) (code q) j b ≤
      money h (target q j hj)-money h q := by
  have checks := run_spec u.test (num_lt q hj)
  have moneyOk := run_spec u.cash (num_lt q hj)
  have e1 : number q j/4=q.val := by unfold number; omega
  have e2 : number q j%4=j := by unfold number; omega
  simp only [stepOk,pass,bill,e1,e2] at checks moneyOk
  have eq : histCode histories q.val = code q := rfl
  rw [eq] at checks moneyOk
  by_cases sameEdge : same cfg.two (code q) j = true
  · rw [perfect p _ _ zp xp sameEdge]
    rw [if_pos sameEdge] at moneyOk
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (of_decide_eq_true moneyOk))
      (mul_nonneg dp.le dp.le)
  rw [if_neg sameEdge,Bool.and_eq_true] at checks moneyOk
  let y := fieldAt f 33 (number q j)
  let w := fieldAt g 33 (number q j)
  have z1 := small_le p.smallBox hj zq checks.1
  have x1 := large_le p.largeBox hj xq checks.2
  have l : reward z (applyWord z (depth q) (code q) zq) (code q) j a ≤ unbias y :=
    logs (pm z j zp) (pp z _ zp) p.pos (z1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right p.low (pp z _ zp).le) (exp_pos _).le))
  have r : -reward x (applyWord x (depth q) (code q) xq) (code q) j b ≤ unbias w :=
    invlogs (pm x j xp) (pp x _ xp) p.big ((mul_le_mul_of_nonneg_right p.high
      (pp x _ xp).le).trans x1)
  have e : unbias y + t*unbias w ≤ money h (target q j hj)-money h q := by
    rcases le_total 0 (unbias w) with d|d
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right p.right d)).trans (amount moneyOk.2)
    exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right p.left d)).trans (amount moneyOk.1)
  linarith only [l,e,mul_le_mul_of_nonneg_left r ((valpos _).trans p.left)]

end SharpT.Frontier.Nine.Bridge
