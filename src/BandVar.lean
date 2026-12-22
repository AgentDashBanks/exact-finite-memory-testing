import BandArc
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Packed

namespace Pin
def base : Nat := 2^75
def shift (v i : Nat) := fieldAt v 80 i
def debit (k v t : Nat) :=
  if t ≤ k then base + (if t=0 then 10^18 else 0)
  else max (shift v (t-(k+1))) (shift v (t-k))
def credit (j y v b i : Nat) := shift v b + (if b+i=j then y else 0)
def step (k l u j y v b : Nat) :=
  let a := 8192*credit j y v b 0
  let z := 8192*debit k v b
  decide (z+l*shift v (b+1) ≤ a+l*shift v b) && decide (z+u*shift v (b+1) ≤ a+u*shift v b)
def ok (k l u j y v d : Nat) :=
  decide (shift v 0 = base ∧ d ≤ 12*(k+1)) &&
    every (step k l u j y v) d &&
    every (fun i => decide (debit k v (d+i) ≤ credit j y v d i)) (k+1)
end Pin

namespace Small
structure Info where
  r : Seed
  h : Nat
  v : List Nat
  depths : Nat
def unit := pt 1
def rate (l u : Nat) := (unit.div (unit.add ((bind (l*10^18) (u*10^18)).div (pt 8192))))
def fee (l u k : Nat) :=
  let q := rate l u
  (((unit.sub q).mul (Data.pow q k)).mul (((pt 104).div (pt 100)).sub q))
variable (o : Info) (k : Nat)
def pct (i : Nat) := fieldAt o.h 8 i
def H (i : Nat) := (pt (pct o i)).div (pt 100)
def lam (i : Nat) := unit.sub ((H o i).div (pt 3))
def allow (i : Nat) :=
  let h := H o i
  let t := h.mul h
  (((unit.add h).add (t.div (pt 2))).add ((t.mul h).div (pt 6))).div ((o.r.data k).B (i+1))
def w (i : Nat) :=
  let u := o.r.data k
  (lam o i).mul ((u.B i).div (u.n k))
def p (i : Nat) :=
  let u := o.r.data k
  ((((u.A i).div (u.m k)).sub ((u.B i).div (u.n k))).div u.d).sub ((w o k i).smul (i+1))
def localOK (l u i : Nat) :=
  let a := o.r.data k
  let b := allow o k i
  decide (pct o i < 300) && (a.B (i+1)).pos && b.nn &&
    Pin.ok k l u (i+1) b.lo.toNat (o.v[i]?.getD 0) (fieldAt o.depths 8 i) &&
    ((((lam o i).sub ((a.d.smul (i+1)).div (pt 3))).mul ((a.A i).div (a.m k))).sub (w o k i)).nn
def mass := total (fun i => (w o k i).smul ((i+1)^2)) k
def sm := ((o.r.data k).L k).sub (total (p o k) k)
def rhoBox (i : Nat) :=
  let m := k-1-i
  ((((mass o k).mul (w o k i)).add ((sm o k).mul (p o k i))).sub
     (((o.r.data k).L k).mul (p o k m))).add
    (total (fun j => (p o k j).mul (p o k (j+(i+1)))) m)
def f (i : Nat) := (o.r.data k).d.mul (rhoBox o k i)
def g (l u i : Nat) := (pt 0).sub (((fee l u k).mul (w o k i)).smul (2*(k+1)^2))
def init (l u : Nat) :=
  let r := o.r
  root k l r.a && root k u r.b && root (k+1) l r.c && root (k+1) u r.d &&
  decide (0 < l ∧ r.c+1 ≤ r.a ∧ r.b+1 ≤ 2*r.c)
def valid (l u : Nat) :=
  let a := o.r.data k
  init o k l u && (a.m k).pos && (a.n k).pos && a.d.pos &&
  every (localOK o k l u) k && Arc.good k (f o k) (g o k l u)
def Cell (k l u : Nat) := ∃ o, valid o k l u = true
def Cover (k l u : Nat) := ∀ a, l ≤ a → a < u → ∃ b c, b ≤ a ∧ a+1 ≤ c ∧ Cell k b c
theorem single {k l u : Nat} (h : Cell k l u) : Cover k l u :=
  fun _ a b => ⟨l,u,a,b,h⟩
theorem append {k l m u : Nat} (p : Cover k l m) (q : Cover k m u) : Cover k l u :=
  fun a al au => if h : a < m then p a al h else q a (by omega) au
end Small
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
