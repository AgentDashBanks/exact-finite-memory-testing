import Frontier.Bellman
namespace SharpT.Frontier.Nine.Bridge
open Packed
def D : Nat := 1000000000
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
structure Box where
  v : Nat
  v2 : Nat
  tail : Nat
  stay : Nat
  shift : Nat
  r : Nat
  u : Nat
  more : Nat
def pull (p : Box) (j : Nat) (w : Row) : Row :=
  let u := (if 1 ≤ j then p.v else 0)*w.a
  let t := u+(if 2 ≤ j then p.v2 else 0)*w.a
  ⟨D*w.b,u+D*w.c,t+p.stay*w.c+p.shift*w.d,t+(if 3 ≤ j then p.tail else 0)*w.a+D*w.d⟩
def form (p : Box) (j : Nat) : Row :=
  if j = 2 then ⟨D,p.u,p.u+p.more,p.u+p.more⟩ else ⟨D,p.r,p.r,p.r⟩
def back (p : Box) : Nat → Nat → Row → Row
  | 0, _, w => w
  | n+1, m, w => back p n (m/4) (pull p (m%4) w)
def cube (y : Nat) :=
  let z := y+60*D
  z^3+3*z*(64*D)^2+2*(64*D)^3
def scale := 6*(64*D)^3
def leRows (a b : Row) (L R : Nat) : Bool :=
  decide (L*a.a ≤ R*b.a) && decide (L*a.b ≤ R*b.b) &&
  decide (L*a.c ≤ R*b.c) && decide (L*a.d ≤ R*b.d)
def small (lo hi : Box) (n m j y base : Nat) : Bool :=
  leRows (back hi n m (pull hi j (form hi j))) (back lo n m (form lo (m%4)))
    (scale^64) (cube y ^ 64 * base)
def large (lo hi : Box) (n m j y base : Nat) : Bool :=
  leRows (back hi n m (form hi (m%4))) (back lo n m (pull lo j (form lo j)))
    (scale^64 * base) (cube y ^ 64)
def histLen (hist i : Nat) := fieldAt hist 24 i / 1048576
def histCode (hist i : Nat) := fieldAt hist 24 i % 1048576
def link (hist dst i : Nat) : Bool :=
  let t := fieldAt dst 12 i
  let n := histLen hist (i/4)
  let m := histLen hist t
  decide (t < 1945) && decide (0 < n) && decide (n ≤ 10) && decide (0 < m) &&
    decide (m ≤ n+1) && decide ((histCode hist (i/4)*4 + i%4) % (4^m) = histCode hist t)
structure Config where
  zL : Box
  zH : Box
  xL : Box
  xH : Box
  zBase : Nat
  xBase : Nat
  low : Nat
  high : Nat
  two : Bool
def same (two : Bool) (m j : Nat) : Bool :=
  (j == 2 && m%4 == 2) || (two && j == 1 && m%4 != 2)
def pass (c : Config) (n m j y z : Nat) : Bool :=
  if same c.two m j then true else
    small c.zL c.zH n m j y c.zBase && large c.xL c.xH n m j z c.xBase
def stepOk (c : Config) (hist f g i : Nat) :=
  pass c (histLen hist (i/4)) (histCode hist (i/4)) (i%4) (fieldAt f 33 i) (fieldAt g 33 i)
def paid (P Q y z b : Nat) := decide (P + y*D + z*b ≤ Q + 4*D*D + 4*D*b)
def bill (c : Config) (hist dst f g h lo hi i : Nat) :=
  let p := fieldAt h 64 (i/4)
  let q := fieldAt h 64 (fieldAt dst 12 i)
  let y := fieldAt f 33 i
  let z := fieldAt g 33 i
  if same c.two (histCode hist (i/4)) (i%4) then decide (p ≤ q)
  else paid p q y z lo && paid p q y z hi
def run (p : Nat → Bool) := scan (fun i => if i < 7780 then p i else true) 13 0
theorem run_spec {p : Nat → Bool} (h : run p = true) {i : Nat} (hi : i < 7780) : p i = true := by
  have q := scan_sound (p:=fun j => if j < 7780 then p j else true) (d:=13) (i:=0)
    h (Nat.zero_le i) (show i < 8192 by omega)
  simpa [hi] using q
end SharpT.Frontier.Nine.Bridge
