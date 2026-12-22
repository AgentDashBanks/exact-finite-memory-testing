import BandRaw
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
structure Data where
  t : Box
  s : Box
  d : Box
  z : Box
  lam : Box
namespace Data
def pow (a : Box) : Nat → Box
  | 0 => pt 1
  | n+1 => (pow a n).mul a
variable (u : Data) (k : Nat)
def A (i : Nat) := pow u.t i
def B (i : Nat) := pow u.s i
def J : Nat → Box
  | 0 => pt 0
  | i+1 => (u.t.mul (J i)).add (u.z.mul (u.B i))
def m := total (fun i => (u.A i).smul (i+1)) k
def n := total (fun i => (u.B i).smul (i+1)) (k+1)
def V := ((((u.B k).smul (k+1)).div u.d).sub
  (total (fun i => (u.J i).smul (i+1)) k)).div (u.m k)
def L := ((u.B k).div (u.n k)).div u.d
def W (i : Nat) := (u.lam.mul (u.B i)).div (u.n k)
def P (i : Nat) := (((u.J i).add ((u.A i).mul (u.V k))).sub
    (((u.B i).smul (i+1)).mul u.lam)).div (u.n k)
def delta (i : Nat) :=
  (((u.t.sub (pt 1)).mul (u.P k i))).add (((u.B i).div (u.n k)).mul
    (u.z.add (u.lam.mul ((((u.t.sub u.s).smul (i+1))).sub u.s))))
def C := total (fun i => (u.W k i).smul ((i+1)^2)) k
def sigma := (u.L k).sub (total (u.P k) k)
def tail :=
  let left := (((u.C k).mul (u.W k (k-1))).add ((u.sigma k).mul (u.P k (k-1)))).sub ((u.L k).mul (u.P k 0))
  ((left.smul (20*k)).sub (pt 1)).nn
def edge (r : Nat) :=
  let m := k-1-(r+1)
  let b := over (u.delta k) (r+1) m
  let v := ((u.C k).mul (u.W k r)).mul ((pt 1).sub u.s)
  let q := (v.sub ((u.sigma k).mul (u.delta k r))).sub ((u.L k).mul (u.delta k m))
  ((q.add ((u.P k m).mul (u.P k (k-1)))).sub ((total (u.P k) m).mul b)).nn
def pass := (u.m k).pos && (u.n k).pos && u.d.pos &&
  every (fun i => (u.P k i).nn) k && u.tail k && every (u.edge k) (k-1)
end Data
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
