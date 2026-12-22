import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck.Arc
abbrev Poly := List Int

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::plus p q

def times (a : Int) (p : Poly) := p.map (a*·)
def prod : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => plus (times a q) (0::prod p q)

def pow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n+1 => prod p (pow p n)

def series (f : Nat → Poly) : Nat → Poly
  | 0 => []
  | n+1 => plus (series f n) (f n)

def divisor : Poly := [8,8]
def num (r : Nat) : Poly := [r, min (r+1) 8]

def wave (r : Nat) : Nat → Poly
  | 0 => []
  | 1 => times 2 (num r)
  | i+2 => plus (prod (times 4 (num r)) (pow divisor (i+1)))
    (plus (prod (times 2 (plus divisor (times (-2) (num r)))) (wave r (i+1)))
      (times (-1) (prod (pow divisor 2) (wave r i))))

def lag (r m n : Nat) := prod (wave r n) (pow divisor (m-n))

def first (r k i : Nat) :=
  plus (times (((k+1:Nat)^2:Nat):Int) (lag r (2*k) (i+1)))
    (times (-(((i+1:Nat)^2:Nat):Int)) (lag r (2*k) (k+1)))

def second (r k i : Nat) :=
  prod (series (fun j => lag r k (j+1)) k) (lag r k (i+1))

def lower (a : Box) (p : Poly) : Poly := p.map (fun t => min (a.lo*t) (a.hi*t))
def margin (r k : Nat) (f g : Nat → Box) :=
  series (fun i => plus (lower (f i) (first r k i)) (lower (g i) (second r k i))) k

def good (k : Nat) (f g : Nat → Box) :=
  every (fun r => (margin r k f g).all (fun a => decide (0 ≤ a))) 9

end SharpT.Frontier.Nine.Ordering.Support.BandCheck.Arc
