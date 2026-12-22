import Frontier.BridgeCode
import Frontier.FifthRaw
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Packed

structure Box where
  b : Bridge.Box
  w : Fifth.Box

structure Ticket where
  zl : Box
  zh : Box
  xl : Box
  xh : Box
  low : Nat
  high : Nat
  f : Nat
  g : Nat
  pot : Nat

def width := 38
def scoreAt (data i : Nat) := fieldAt data width i / 16
def depthAt (data i : Nat) := fieldAt data width i % 16

namespace Triple
def row (p : Box) (j : Nat) : Fifth.Row :=
  if j = 3 then Fifth.form p.w j else
    ⟨Fifth.D,p.b.u,p.b.u+p.b.more,p.b.u+p.b.more,p.b.u+p.b.more⟩

def small (lo hi : Box) (n m j y base : Nat) : Bool :=
  Fifth.leRows (Fifth.back hi.w n m (Fifth.pull hi.w j (row hi j)))
    (Fifth.back lo.w n m (row lo (m%5)))
    (Fifth.scale^64) (Fifth.cube y ^ 64 * base)
def large (lo hi : Box) (n m j y base : Nat) : Bool :=
  Fifth.leRows (Fifth.back hi.w n m (row hi (m%5)))
    (Fifth.back lo.w n m (Fifth.pull lo.w j (row lo j)))
    (Fifth.scale^64 * base) (Fifth.cube y ^ 64)
end Triple

def payment (p q y z low high fee : Nat) : Bool :=
  Bridge.paid (p+fee) q y z low && Bridge.paid (p+fee) q y z high

namespace Pair
def same (m j : Nat) : Bool :=
  (j == 1 && m%4 != 2) || (j == 2 && m%4 == 2)

def pass (c : Ticket) (n m j p q y z d e : Nat) : Bool :=
  if same m j then decide (p ≤ q) else
    decide (d ≤ n) && decide (e ≤ n) &&
    payment p q y z c.low c.high 100000000000000 &&
    Bridge.small c.zl.b c.zh.b d m j y c.zl.b.r &&
    Bridge.large c.xl.b c.xh.b e m j z c.xh.b.r

def test (c : Ticket) (hist dst i : Nat) : Bool :=
  let a := fieldAt hist 24 (i/4)
  pass c (a/1048576) (a%1048576) (i%4)
    (fieldAt c.pot 64 (i/4)) (fieldAt c.pot 64 (fieldAt dst 12 i))
    (scoreAt c.f i) (scoreAt c.g i) (depthAt c.f i) (depthAt c.g i)
end Pair
namespace Triple
def same (m j : Nat) : Bool :=
  (j == 2 && m%5 != 3) || (j == 3 && m%5 == 3)

def pass (c : Ticket) (n m j p q y z d e : Nat) : Bool :=
  if same m j then decide (p ≤ q) else
    decide (d ≤ n) && decide (e ≤ n) &&
    payment p q y z c.low c.high 60000000000000 &&
    small c.zl c.zh d m j y c.zl.b.u &&
    large c.xl c.xh e m j z c.xh.b.u

def test (c : Ticket) (hist dst i : Nat) : Bool :=
  let a := fieldAt hist 32 (i/5)
  pass c (a/268435456) (a%268435456) (i%5)
    (fieldAt c.pot 64 (i/5)) (fieldAt c.pot 64 (fieldAt dst 12 i))
    (scoreAt c.f i) (scoreAt c.g i) (depthAt c.f i) (depthAt c.g i)
end Triple
end SharpT.Frontier.Nine.Ordering.Support.Relax
