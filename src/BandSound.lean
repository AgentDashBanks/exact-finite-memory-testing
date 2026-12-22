import BandReady
import BandFit
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

lemma Holds.sup (p : Holds a x) (q : Holds b y) : Holds (a.sup b) (max x y) := by
  unfold Holds Box.sup
  simp only [Int.cast_max, max_mul_of_nonneg _ _ dp.le]
  exact ⟨max_le_max p.1 q.1,max_le_max p.2 q.2⟩

def top (g : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (top g i n) (g (i+n))

lemma over_ok {f : ℕ → Box} {g : ℕ → ℝ}
    (e : ∀ j, j<n → Holds (f (i+j)) (g (i+j))) :
    Holds (over f i n) (top g i n) := by
  induction n with
  | zero => simpa [over,top] using point 0
  | succ n ih =>
    rw [over,top]
    exact (ih (fun j h => e j (by omega))).sup (e n (by omega))

lemma le_top (g : ℕ → ℝ) (i : ℕ) (h : j<n) : g (i+j) ≤ top g i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [top]
    by_cases l : j=n
    · rw [l];exact le_max_right _ _
    exact (ih (by omega)).trans (le_max_left _ _)

variable {u : Data}
lemma Ready.edge_ok (f : Ready u k x) {r : ℕ} (rk : r+1<k) (raw : u.edge k r = true) :
    Fee.Edge (second (W k x) len) (∑ i,C k x i) (C k x (Fin.last k)) k
      (entry (W k x)) (P k x) r := by
  let m := k-1-(r+1)
  let g (i : ℕ) := P k x (i+1)-P k x i
  refine ⟨top g (r+1) m,?_,?_⟩
  · intro i h
    rw [Nat.add_comm i (r+1)]
    exact le_top g (r+1) h
  have bound : Holds (over (u.delta k) (r+1) m) (top g (r+1) m) :=
    over_ok (fun j h => f.valDelta (by unfold m at h;omega))
  have sum : Holds (total (u.P k) m) (∑ i ∈ range m, P k x i) :=
    sum_box (fun i h => f.valP (by unfold m at h;omega))
  have eq : entry (W k x) r * (1-S k x)=entry (W k x) r-entry (W k x) (r+1) := by
    rw [ww (by omega : r<k),ww rk,pow_succ];ring
  have V' : Holds (((u.C k).mul (u.W k r)).mul ((pt 1).sub u.s))
      (second (W k x) len*(entry (W k x) r-entry (W k x) (r+1))) := by
    rw [←eq,←mul_assoc]
    exact (f.valC.mul (f.valW (by omega : r<k))).mul (one.sub f.fit.2.1)
  have h := (V'.sub (f.valSig.mul (f.valDelta rk))).sub
    (f.valL.mul (f.valDelta (by unfold m;omega : m+1<k)))
  exact ((h.add ((f.valP (by unfold m;omega : m<k)).mul
    (f.valP (by omega : k-1<k)))).sub (sum.mul bound)).nn raw

theorem sound (kp : 0<k) (xp : 0<x) (fit : Fit u k x) (pass : u.pass k = true) :
    Fee.Differences k (W k x) (C k x) := by
  simp only [Data.pass,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨mp,np⟩,gd⟩,pos⟩,tail⟩,edges⟩ := pass
  have f : Ready u k x := ⟨fit,xp,kp,mp,np,gd⟩
  refine ⟨fun i h => (f.valP h).nn (every_ok pos h),
    fun r h => f.edge_ok h (every_ok edges (by omega : r<k-1)),?_⟩
  have t := ((f.valC.mul (f.valW (by omega : k-1<k))).add
    (f.valSig.mul (f.valP (by omega : k-1<k)))).sub (f.valL.mul (f.valP kp))
  have h := ((t.smul (20*k)).sub one).nn tail
  push_cast at h
  exact (div_le_iff₀ (by positivity : (0:ℝ)<20*k)).mpr (sub_nonneg.mp h)

theorem of_cover (kp : 0<k) (l : (k:ℝ) ≤ x) (h : x < (k:ℝ)+1)
    (c : Cover k (8192*k) (8192*(k+1))) : Fee.Differences k (W k x) (C k x) := by
  have xp : 0<x := (Nat.cast_pos.mpr kp).trans_le l
  have lo : 8192*k ≤ ⌊8192*x⌋₊ := Nat.le_floor (by push_cast;linarith)
  have up : ⌊8192*x⌋₊ < 8192*(k+1) := (Nat.floor_lt (by positivity)).mpr (by push_cast;linarith)
  obtain ⟨b,d,lb,ud,r,ok⟩ := c _ lo up
  have a' : (b:ℝ) ≤ 8192*x := (Nat.cast_le.mpr lb).trans (Nat.floor_le (by positivity))
  have b' : 8192*x ≤ (d:ℝ) := by
    have e := Nat.cast_le (α:=ℝ) |>.mpr ud
    push_cast at e
    exact (Nat.lt_floor_add_one _).le.trans e
  obtain ⟨f,p⟩ := fit_seed kp a' b' ok
  exact sound kp xp f p

#print axioms of_cover
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
