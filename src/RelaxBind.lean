import RelaxPrice
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair
open scoped Classical

def Fits (l h : Box) (s : Bridge.Side) := Bridge.Inside l.b h.b s

structure Good (c : Ticket) (x : ℝ) (xp : 1 < x) : Prop where
  zbox : Fits c.zl c.zh (Bridge.Zside xp)
  xbox : Fits c.xl c.xh (Bridge.Xside xp)
  low : Bridge.val c.zl.b.r ≤ L x⁻¹ 2
  high : L x 2 ≤ Bridge.val c.xh.b.r
  cost : Bridge.val c.low ≤ slope x 2 ∧ slope x 2 ≤ Bridge.val c.high

def Node (t : ℝ) (A : Bridge.H → ℝ) := ∀ e : SecondPath.Edge,
  let d := A (Bridge.target e.1 e.2.1.val e.2.1.isLt) - A e.1
  if SecondPath.matched e then 0 ≤ d else SecondPath.score e t + 1/10000 ≤ d

lemma pos (s : Bridge.Side) (j : ℕ) {v : Bridge.V} (h : 0 < Bridge.A v) :
    0 < Bridge.P s j (Bridge.move s j v) := by
  apply lt_of_lt_of_le _ (Bridge.pa _ _ _)
  rw [Bridge.ma]
  exact add_pos_of_nonneg_of_pos (Bridge.move s j v).ha h

lemma single {x : ℝ} {xp : 1 < x} {c : Ticket} (ok : Good c x xp)
    (a : SecondPath.Edge) (p q y z d e : ℕ)
    (test : pass c (Bridge.depth a.1) (Bridge.code a.1) a.2.1.val p q y z d e = true) :
    if SecondPath.matched a then 0 ≤ coins q - coins p else
      SecondPath.score a (log x) + 1/10000 ≤ coins q - coins p := by
  have same_eq : same (Bridge.code a.1) a.2.1.val = true ↔ SecondPath.matched a := by
    simp [same,SecondPath.matched]
  unfold pass at test
  by_cases matchEdge : SecondPath.matched a
  · rw [if_pos matchEdge]
    rw [if_pos (same_eq.mpr matchEdge),decide_eq_true_eq] at test
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr test)
      (mul_pos Bridge.dp Bridge.dp).le)
  rw [if_neg matchEdge]
  rw [if_neg (mt same_eq.mp matchEdge)] at test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨hd,he⟩,money⟩,l⟩,h⟩ := test
  have x0 := zero_lt_one.trans xp
  let s := Bridge.Zside xp
  let t := Bridge.Xside xp
  obtain ⟨i,hi⟩ := (shorten s a.1 a.2.1.val (L x⁻¹ 2) a.2.2.1 hd).1
  obtain ⟨j,hj⟩ := (shorten t a.1 a.2.1.val (L x 2) a.2.2.2 he).2
  have zp := (survives s (ray i) d (Bridge.code a.1)).mpr (ray_pos i)
  have bp := (survives t (ray j) e (Bridge.code a.1)).mpr (ray_pos j)
  have small_bound : short s a.1 a.2.1.val (L x⁻¹ 2) d i ≤ Bridge.unbias y :=
    Bridge.logs (pos s _ zp) (Bridge.pp s _ zp) (lp (inv_pos.mpr x0) (by decide))
      ((Bridge.small_le ok.zbox a.2.1.isLt (ray i) l).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ok.low (Bridge.pp s _ zp).le) (exp_pos _).le))
  have large_bound : -(short t a.1 a.2.1.val (L x 2) e j) ≤ Bridge.unbias z :=
    Bridge.invlogs (pos t _ bp) (Bridge.pp t _ bp) (lp x0 (by decide))
      ((mul_le_mul_of_nonneg_right ok.high (Bridge.pp t _ bp).le).trans
        (Bridge.large_le ok.xbox a.2.1.isLt (ray j) h))
  have m := pay ok.cost money
  rw [show coins 100000000000000 = (1/10000:ℝ) by norm_num [coins,Bridge.D]] at m
  have v := mul_le_mul_of_nonneg_left ((neg_le_neg hj).trans large_bound)
    (positiveSlope x0 (k:=2) (by decide))
  have b := hi.trans small_bound
  simp only [SecondPath.score,exp_log x0,dif_pos xp]
  unfold gain at b v
  unfold s at b
  unfold t at v
  linarith only [m,v,b]

def potential (c : Ticket) (q : Bridge.H) := coins (Packed.fieldAt c.pot 64 q.val)
def Verified (c : Ticket) := Bridge.run (test c Bridge.histories Bridge.targets) = true

theorem accept {x : ℝ} {xp : 1 < x} {c : Ticket} (ok : Good c x xp) (u : Verified c) :
    Node (log x) (potential c) := by
  intro a
  have v := Bridge.run_spec u (Bridge.num_lt a.1 a.2.1.isLt)
  have y : Bridge.number a.1 a.2.1.val/4 = a.1.val := by unfold Bridge.number;omega
  have z : Bridge.number a.1 a.2.1.val%4 = a.2.1.val := by unfold Bridge.number;omega
  simp only [test,y,z] at v
  exact single ok a _ _ _ _ _ _ v

end Pair

namespace Triple
open scoped Classical


structure Good (c : Ticket) (x : ℝ) (xp : 1 < x) : Prop where
  zbox : Fits c.zl c.zh (Fifth.Zside xp)
  xbox : Fits c.xl c.xh (Fifth.Xside xp)
  low : Bridge.val c.zl.b.u ≤ L x⁻¹ 3
  high : L x 3 ≤ Bridge.val c.xh.b.u
  cost : Bridge.val c.low ≤ slope x 3 ∧ slope x 3 ≤ Bridge.val c.high

def Node (t : ℝ) (A : Route.H → ℝ) := ∀ e : Route.Edge,
  let d := A (Route.target e.1 e.2.1.val e.2.1.isLt) - A e.1
  if Route.matched e then 0 ≤ d else Route.score e t + 6/100000 ≤ d

lemma pos (s : Fifth.Side) (j : ℕ) {v : Fifth.V} (h : 0 < Fifth.A v) :
    0 < Route.P s j (Fifth.move s j v) := by
  apply lt_of_lt_of_le _ (Route.pa _ _ _)
  rw [Fifth.ma]
  exact add_pos_of_nonneg_of_pos (Fifth.move s j v).ha h

lemma single {x : ℝ} {xp : 1 < x} {c : Ticket} (ok : Good c x xp)
    (a : Route.Edge) (p q y z d e : ℕ)
    (test : pass c (Route.depth a.1) (Route.code a.1) a.2.1.val p q y z d e = true) :
    if Route.matched a then 0 ≤ coins q - coins p else
      Route.score a (log x) + 6/100000 ≤ coins q - coins p := by
  have same_eq : same (Route.code a.1) a.2.1.val = true ↔ Route.matched a := by
    simp [same,Route.matched]
  unfold pass at test
  by_cases matchEdge : Route.matched a
  · rw [if_pos matchEdge]
    rw [if_pos (same_eq.mpr matchEdge),decide_eq_true_eq] at test
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr test)
      (mul_pos Bridge.dp Bridge.dp).le)
  rw [if_neg matchEdge]
  rw [if_neg (mt same_eq.mp matchEdge)] at test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨hd,he⟩,money⟩,l⟩,h⟩ := test
  have x0 := zero_lt_one.trans xp
  let s := Fifth.Zside xp
  let t := Fifth.Xside xp
  obtain ⟨i,hi⟩ := (shorten s a.1 a.2.1.val (L x⁻¹ 3) a.2.2.1 hd).1
  obtain ⟨j,hj⟩ := (shorten t a.1 a.2.1.val (L x 3) a.2.2.2 he).2
  have zp := (survives s (ray i) d (Route.code a.1)).mpr (ray_pos i)
  have bp := (survives t (ray j) e (Route.code a.1)).mpr (ray_pos j)
  have small_bound : short s a.1 a.2.1.val (L x⁻¹ 3) d i ≤ Bridge.unbias y :=
    Bridge.logs (pos s _ zp) (Route.pp s _ zp) (lp (inv_pos.mpr x0) (by decide))
      ((small_le ok.zbox a.2.1.isLt (ray i) l).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ok.low (Route.pp s _ zp).le) (exp_pos _).le))
  have large_bound : -(short t a.1 a.2.1.val (L x 3) e j) ≤ Bridge.unbias z :=
    Bridge.invlogs (pos t _ bp) (Route.pp t _ bp) (lp x0 (by decide))
      ((mul_le_mul_of_nonneg_right ok.high (Route.pp t _ bp).le).trans
        (large_le ok.xbox a.2.1.isLt (ray j) h))
  have m := pay ok.cost money
  rw [show coins 60000000000000 = (6/100000:ℝ) by norm_num [coins,Bridge.D]] at m
  have v := mul_le_mul_of_nonneg_left ((neg_le_neg hj).trans large_bound)
    (positiveSlope x0 (k:=3) (by decide))
  have b := hi.trans small_bound
  simp only [Route.score,exp_log x0,dif_pos xp]
  unfold gain at b v
  unfold s at b
  unfold t at v
  linarith only [m,v,b]

def potential (c : Ticket) (q : Route.H) := coins (Packed.fieldAt c.pot 64 q.val)
def Verified (c : Ticket) := Route.run (test c Route.histories Route.targets) = true

theorem accept {x : ℝ} {xp : 1 < x} {c : Ticket} (ok : Good c x xp) (u : Verified c) :
    Node (log x) (potential c) := by
  intro a
  have v := Route.run_spec u (Route.num_lt a.1 a.2.1.isLt)
  have y : Route.number a.1 a.2.1.val/5 = a.1.val := by unfold Route.number;omega
  have z : Route.number a.1 a.2.1.val%5 = a.2.1.val := by unfold Route.number;omega
  simp only [test,y,z] at v
  exact single ok a _ _ _ _ _ _ v

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
