/- A self-contained, kernel-reducible checker. Each edge has an implicit
   source e / 4. Target, biased cost and potential use 12, 40, 32 bits. -/
namespace SharpT.Frontier.Nine.Packed

def fieldAt (data width i : Nat) := (data >>> (width*i)) % (2^width)
def bias : Nat := 2^39
def valid (dst weight pot i : Nat) : Bool :=
  let j := fieldAt dst 12 i
  decide (j < 1945) &&
  decide (fieldAt pot 32 (i/4) + fieldAt weight 40 i ≤ fieldAt pot 32 j + bias)

/-- Dividing into powers of two limits recursion depth in kernel reduction. -/
def scan (p : Nat → Bool) : Nat → Nat → Bool
  | 0, i => p i
  | d+1, i => scan p d i && scan p d (i+2^d)

theorem scan_sound {p : Nat → Bool} {d i j : Nat} (h : scan p d i = true)
    (l : i ≤ j) (u : j < i+2^d) : p j = true := by
  induction d generalizing i with
  | zero => simp at u; have : i=j := by omega
            exact this ▸ (show p i = true from h)
  | succ d ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [Nat.pow_succ] at u
    by_cases t : j < i+2^d
    · exact ih h.1 l t
    exact ih h.2 (by omega) (by omega)

def check (dst weight pot : Nat) : Bool :=
  scan (fun i => if i < 7780 then valid dst weight pot i else true) 13 0

theorem sound {dst weight pot : Nat} (h : check dst weight pot = true) (i : Nat) (hi : i < 7780) :
    fieldAt dst 12 i < 1945 ∧
    fieldAt pot 32 (i/4) + fieldAt weight 40 i ≤ fieldAt pot 32 (fieldAt dst 12 i) + bias := by
  have a := scan_sound (d:=13) (i:=0) (j:=i)
    (p:=fun i => if i < 7780 then valid dst weight pot i else true) h
    (Nat.zero_le _) (show i < 8192 by omega)
  simpa [hi,valid] using a

end SharpT.Frontier.Nine.Packed
