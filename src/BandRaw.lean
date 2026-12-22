import Frontier.Bellman
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
structure Box where
  lo : Int
  hi : Int
def D : Int := 10^18
def pt (i : Nat) : Box := ⟨i*D,i*D⟩
def bind (i j : Nat) : Box := ⟨i,j⟩
def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Box.sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def Box.smul (a : Box) (n : Nat) : Box := ⟨a.lo*n,a.hi*n⟩
def Box.floor (a : Box) : Box := ⟨a.lo/D,-((-a.hi)/D)⟩
def Box.mul (a b : Box) : Box :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  Box.floor ⟨min (min p q) (min r s),max (max p q) (max r s)⟩
def Box.inv (a : Box) : Box := ⟨D^2/a.hi,-((-D^2)/a.lo)⟩
def Box.div (a b : Box) := a.mul b.inv
def Box.nn (a : Box) := decide (0 ≤ a.lo)
def Box.pos (a : Box) := decide (0 < a.lo)
def Box.symm (a : Box) : Box := ⟨-a.hi,a.hi⟩
def Box.sup (a b : Box) : Box := ⟨max a.lo b.lo,max a.hi b.hi⟩
def total (f : Nat → Box) : Nat → Box
  | 0 => pt 0
  | n+1 => (total f n).add (f n)
def over (f : Nat → Box) (i : Nat) : Nat → Box
  | 0 => pt 0
  | n+1 => (over f i n).sup (f (i+n))
def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
