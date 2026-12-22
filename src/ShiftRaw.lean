import Frontier.Bellman
namespace SharpT.Frontier.Nine.Ordering.Support.Shift
open Packed
def base : Nat := 2^46
def unit : Nat := 1000000
def Q (k : Nat) := 5*k*unit
def Z (k : Nat) := Q k+21*unit
def S (v i : Nat) := fieldAt v 48 i
def subtr (k v t : Nat) :=
  if t ≤ k then base + (if t = 0 then Q k else 0)
  else max (S v (t-(k+1))) (S v (t-k))
def plus (k j v b i : Nat) := S v b + (if b+i = j then Z k else 0)
def test (k j v b : Nat) :=
  let m := plus k j v b 0
  let n := subtr k v b
  let s := S v b
  let t := S v (b+1)
  decide (n + k*t ≤ m + k*s) && decide (n+(k+1)*t ≤ m+(k+1)*s)
def doneAt (k j d v i : Nat) := decide (subtr k v (d+i) ≤ plus k j v d i)
def good (k j d v : Nat) : Bool :=
  decide (S v 0 = base) &&
    scan (fun b => if b < d then test k j v b else true) 9 0 &&
    scan (fun i => if i ≤ k then doneAt k j d v i else true) 6 0
end SharpT.Frontier.Nine.Ordering.Support.Shift
