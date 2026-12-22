import BandTest
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
def rawMass (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a*((10^18)^n+rawMass a n)
def root (k u a : Nat) := decide (0 < a ∧ 8192*rawMass a k ≤ u*(10^18)^k ∧
    u*(10^18)^k ≤ 8192*rawMass (a+1) k)
structure Seed where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def Box.third (a : Box) := (a.sub ((a.mul a).div (pt 2))).add (((a.mul a).mul a).div (pt 3))
def Box.fourth (a : Box) := a.third.sub (((a.mul a).mul (a.mul a)).div (pt 4))
def Box.half (a : Box) := ((pt 1).add (a.div (pt 2))).add ((a.mul a).symm)
namespace Seed
variable (r : Seed)
def left := ((bind r.a r.a).div (bind (r.c+1) (r.c+1))).sub (pt 1)
def right := ((bind (r.b+1) (r.b+1)).div (bind r.d r.d)).sub (pt 1)
def T := bind r.a (r.b+1)
def S := bind r.c (r.d+1)
def y := (r.T.div r.S).sub (pt 1)
def data (k : Nat) : Data :=
  ⟨r.T,r.S,⟨r.left.fourth.lo,r.right.third.hi⟩,r.S.mul r.y.half,
   (pt 1).sub ((pt (if k=11 then 27 else 31)).div (pt (15*k)))⟩
def valid (k l u : Nat) :=
  root k l r.a && root k u r.b && root (k+1) l r.c && root (k+1) u r.d &&
  decide (0 < l ∧ r.c+1 ≤ r.a ∧ r.b+1 ≤ 2*r.c) && (r.data k).pass k
end Seed
def Cell (k l u : Nat) := ∃ r : Seed, r.valid k l u = true
def Cover (k l u : Nat) := ∀ a, l ≤ a → a < u → ∃ b c, b ≤ a ∧ a+1 ≤ c ∧ Cell k b c
theorem single {k l u : Nat} (h : Cell k l u) : Cover k l u :=
  fun _ a b => ⟨l,u,a,b,h⟩
theorem append {k l m u : Nat} (p : Cover k l m) (q : Cover k m u) : Cover k l u := by
  intro a al au
  by_cases h : a < m
  · exact p a al h
  exact q a (by omega) au
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
