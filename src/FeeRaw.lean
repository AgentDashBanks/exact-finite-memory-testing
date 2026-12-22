import Frontier.Bellman
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
open Packed
def D : Nat := 1000000000000
def base : Nat := 2^61
def S (v i : Nat) := fieldAt v 64 i
def debit (k n t v a : Nat) :=
  if a ≤ k then base + (if a < n then t else 0)
  else max (S v (a-(k+1))) (S v (a-k))
def credit (k m r e v b i : Nat) :=
  S v b + (if b+i < m then r else 0) + (if b+i = k+1 then e else 0)
def step (k l u m r n t e v b : Nat) : Bool :=
  let a := 4 * credit k m r e v b 0
  let z := 4 * debit k n t v b
  decide (z+l*S v (b+1) ≤ a+l*S v b) && decide (z+u*S v (b+1) ≤ a+u*S v b)
def check (k l u m r n t e v : Nat) : Bool :=
  decide (S v 0 = base) &&
    scan (fun b => if b < 12*(k+1) then step k l u m r n t e v b else true) 10 0 &&
    scan (fun i => if i ≤ k then decide (debit k n t v (12*(k+1)+i) ≤ credit k m r e v (12*(k+1)) i) else true) 6 0
structure Cert where
  h : Nat
  r : Nat
  v : Nat
def short (k l u w m j : Nat) (c : Cert) : Bool :=
  let h := c.h
  decide (0 < c.r) &&
  decide (6*D^2*c.r ≤ 6*D^3+6*D^2*h+3*D*h^2+h^3) &&
  decide (101*(u+4)*h*4^j + (u+4)*w*101*4^j ≤ 400*h*4^j+(u+4)*w*100*(l+4)^j) &&
  check k l u m c.r k D 0 c.v
def long (k l u w t v : Nat) : Bool :=
  decide (103*(D*(l+4)+4*t)*w + 404*D*t ≤ 100*(l+4)*D*t) &&
  check k l u 0 0 (k+1) t D v
def success (k l u a b : Nat) (s z y : Cert) (t v : Nat) :=
  short k l u a (k-1) 1 s && short k l u a (k-2) 2 z && short k l u a 1 3 y && long k l u b t v
def Hit (k l u a b : Nat) := ∃ s z y t v, success k l u a b s z y t v = true
end SharpT.Frontier.Nine.Ordering.Support.Fee
