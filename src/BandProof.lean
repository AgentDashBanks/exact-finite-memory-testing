import BandArc
import BandBox
import SupportPoly
import BandVar
import ShiftResult
import BandReady
import ShiftDiscount
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck.Arc
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

variable {r m : ℕ} {t z : ℝ}

def atR (t : ℝ) : Poly → ℝ
  | [] => 0
  | a::p => (a:ℝ)+t*atR t p
lemma addR (p q : Poly) : atR t (plus p q) = atR t p + atR t q := by
  induction p generalizing q with
  | nil => simp [plus,atR]
  | cons a p ih => cases q <;> simp [plus,atR,ih] <;> ring
lemma timesR (a : ℤ) (p : Poly) : atR t (times a p) = (a:ℝ)*atR t p := by
  induction p with
  | nil => simp [times,atR]
  | cons b p ih => unfold times at *; simp [atR,ih];ring

lemma prodR (p q : Poly) : atR t (prod p q) = atR t p * atR t q := by
  induction p with
  | nil => simp [prod,atR]
  | cons a p ih => rw [prod,addR,timesR,atR,ih,atR];ring

lemma powR (p : Poly) (i : ℕ) : atR t (pow p i) = atR t p ^ i := by
  induction i with
  | zero => simp [pow,atR]
  | succ i ih => rw [pow,prodR,ih,pow_succ']

lemma seriesR (f : ℕ → Poly) (i : ℕ) :
    atR t (series f i) = ∑ j ∈ range i, atR t (f j) := by
  induction i with
  | zero => simp [series,atR]
  | succ i ih => rw [series,addR,ih,sum_range_succ]

lemma lowerR (a' : Holds a x) (p : Poly) (ht : 0 ≤ t) :
    atR t (lower a p) ≤ x*D*atR t p := by
  induction p with
  | nil => simp [lower,atR]
  | cons v p ih =>
    unfold lower at *
    rw [List.map_cons,atR,atR,Int.cast_min,Int.cast_mul,Int.cast_mul,mul_add (x*D),mul_left_comm (x*D) t]
    apply add_le_add _ (mul_le_mul_of_nonneg_left ih ht)
    rcases le_total 0 (v:ℝ) with u|u
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right a'.1 u)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right a'.2 u)

lemma allR (p : Poly) (ht : 0 ≤ t) (h : p.all (fun a => decide (0 ≤ a)) = true) :
    0 ≤ atR t p := by
  induction p with
  | nil => simp [atR]
  | cons v p ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (Int.cast_nonneg.mpr h.1) (mul_nonneg ht (ih h.2))

lemma waveR (h : atR t (num r) = z * atR t divisor) (i : ℕ) :
    atR t (wave r i) = (lagPoly i).eval z * atR t divisor ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [wave,atR,lagPoly]
  | one => simp [wave,timesR,h,lagPoly];ring
  | more i ih jh =>
    rw [wave,addR,prodR,timesR,powR,addR,prodR,timesR,addR,timesR,timesR,prodR,powR,ih,jh,h,lagPoly]
    simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_one,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
    ring

lemma lagR (h : atR t (num r) = z * atR t divisor) (e : n ≤ m) :
    atR t (lag r m n) = (lagPoly n).eval z * atR t divisor ^ m := by
  rw [lag,prodR,powR,waveR h, mul_assoc,←pow_add,Nat.add_sub_of_le e]

theorem chart (a : 0 ≤ z) (b : z ≤ 1) :
    ∃ r : ℕ, r < 9 ∧ ∃ t : ℝ, 0 ≤ t ∧ atR t (num r) = z * atR t divisor := by
  rcases b.eq_or_lt with e|e
  · exact ⟨8,by decide,0,le_rfl,by norm_num [num,divisor,atR,e]⟩
  let r := ⌊8*z⌋₊
  have h : r < 8 := (Nat.floor_lt (by positivity)).mpr (by norm_num;linarith)
  have d : 0 < (r:ℝ)+1-8*z := sub_pos.mpr (Nat.lt_floor_add_one _)
  have u : (r:ℝ) ≤ 8*z := Nat.floor_le (by positivity)
  refine ⟨r,by omega,(8*z-r)/(r+1-8*z),div_nonneg (sub_nonneg.mpr u) d.le,?_⟩
  simp only [num,min_eq_left (show r+1 ≤ 8 by omega),min_eq_left (show (r:ℤ)+1 ≤ 8 by omega)]
  norm_num [divisor,atR]
  field_simp
  ring
end SharpT.Frontier.Nine.Ordering.Support.BandCheck.Arc

namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck.Arc
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

variable {r m : ℕ} {t z : ℝ}

variable {θ : ℝ}
lemma atLag (h : atR t (num r) = (1-cos θ)/2 * atR t divisor) (e : n ≤ m) :
    atR t (lag r m n) = trigLoss θ n * atR t divisor ^ m := by
  rw [lagR h e,eval_lagPoly]

lemma firstR (h : atR t (num r) = (1-cos θ)/2 * atR t divisor) (e : i < k) :
    atR t (first r k i) =
      ((k:ℝ)+1)^2 * adjLag θ k i * atR t divisor ^ (2*k) := by
  rw [first,addR,timesR,timesR,atLag h (by omega : i+1 ≤ 2*k),atLag h (by omega : k+1 ≤ 2*k)]
  unfold adjLag residual
  push_cast
  have p : 0 < (k:ℝ)+1 := by positivity
  field_simp
  ring

lemma secondR (h : atR t (num r) = (1-cos θ)/2 * atR t divisor) (e : i < k) :
    atR t (second r k i) =
      totalLag k θ * trigLoss θ (↑(i+1:ℕ)) * atR t divisor ^ (2*k) := by
  have z : atR t (series (fun j => lag r k (j+1)) k) = totalLag k θ * atR t divisor^k := by
    rw [seriesR,totalLag,sum_mul]
    exact sum_congr rfl fun j hj => atLag h (mem_range.mp hj)
  rw [second,prodR,z,atLag h e,show 2*k=k+k by omega,pow_add]
  ring

theorem checked {f g : ℕ → Box} {w : Fin (k+1) → ℝ}
    (xp : 0 < x) (kp : 0 < k) (zw : w (Fin.last k)=0)
    (fit : ∀ i, i < k → Holds (f i) (dg x k*rho w (mixed w (tiltE k x) len) i))
    (cost : ∀ i, i < k → Holds (g i) (0-price x k*entry w i*(↑(2*(k+1)^2:ℕ):ℝ)))
    (check : good k f g = true) : Band x k w := by
  intro θ _ _
  obtain ⟨r,hr,t,ht,h⟩ := chart (z:=(1-cos θ)/2) (by linarith [cos_le_one θ])
    (by linarith [neg_one_le_cos θ])
  let c := mixed w (tiltE k x) len
  let R := rho w c
  let factor := (D:ℝ)*((k:ℝ)+1)^2*atR t divisor^(2*k)
  have dp' : 0 < atR t divisor := by norm_num [atR,divisor];linarith
  have fp : 0 < factor := by unfold factor;have := dp;positivity
  have main : 0 ≤ factor*(dg x k*(∑ i ∈ range k, R i * adjLag θ k i) -
      2*price x k*totalLag k θ*(∑ i ∈ range k, entry w i*trigLoss θ (↑(i+1:ℕ)))) := by
    have pos := allR (margin r k f g) ht (every_ok check hr)
    rw [margin,seriesR] at pos
    apply pos.trans
    rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have ik := mem_range.mp hi
    rw [addR]
    apply (add_le_add (lowerR (fit i ik) _ ht) (lowerR (cost i ik) _ ht)).trans
    rw [firstR h ik,secondR h ik]
    unfold factor R c
    push_cast
    exact le_of_eq (by ring)
  have t' := nonneg_of_mul_nonneg_right main fp
  have mom : ∑ i ∈ range (k+1), R i*(↑(i+1:ℕ):ℝ)^2 = 0 :=
    rho_zero w _ (tilt_first xp kp)
  have z : (∑ i ∈ range k, entry w i*trigLoss θ (↑(i+1:ℕ))) = dot w (realLag θ) := by
    have e := entry_sum w (fun i v => v*trigLoss θ (↑(i+1:ℕ)))
    rw [zw,zero_mul,add_zero] at e
    rw [←e]
    simp [dot,realLag,trigLoss,len]
  rw [adjust_sum R θ mom,z] at t'
  unfold R at t'
  rw [rho_angle] at t'
  have gp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  dsimp only
  rw [←mul_div_assoc,div_le_iff₀ gp]
  unfold c at t'
  linarith only [t']
end SharpT.Frontier.Nine.Ordering.Support.BandCheck.Arc

namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck.Pin
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {l u v y' b d : ℕ}

variable {z : ℕ}
def est (k j z v b i : ℕ) : ℝ :=
  (credit j z v b i : ℝ) - debit k v (b+i)
def inc (v b : ℕ) : ℝ := (shift v (b+1) : ℝ) - shift v b

lemma head {k j b v : ℕ} (lo : (l:ℝ) ≤ 8192*x) (hi : 8192*x ≤ (u:ℝ))
    (p : 0 < x) (e : step k l u j z v b = true) : inc v b ≤ est k j z v b 0 / x := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at e
  have a : 8192*(debit k v b:ℝ)+l*(shift v (b+1):ℝ) ≤ 8192*credit j z v b 0 + (l:ℝ)*shift v b :=
    by exact_mod_cast e.1
  have c : 8192*(debit k v b:ℝ)+u*(shift v (b+1):ℝ) ≤ 8192*credit j z v b 0 + (u:ℝ)*shift v b :=
    by exact_mod_cast e.2
  rw [le_div_iff₀ p]
  have left : inc v b*(l:ℝ) ≤ 8192*est k j z v b 0 := by
    unfold inc est;simp only [Nat.add_zero]; linarith only [a]
  have right : inc v b*(u:ℝ) ≤ 8192*est k j z v b 0 := by
    unfold inc est;simp only [Nat.add_zero]; linarith only [c]
  rcases le_total 0 (inc v b) with hp|hn
  · linarith only [(mul_le_mul_of_nonneg_left hi hp).trans right]
  linarith only [(mul_le_mul_of_nonpos_left lo hn).trans left]

lemma next (i : ℕ) : est k j z v (b+1) i = est k j z v b (i+1) + inc v b := by
  have e : b+1+i = b+(i+1) := by omega
  simp only [est,credit,inc,e,Nat.cast_add]
  ring

lemma last (hj : j ≤ k) : est k j z v (b+1) k ≤ min 0 (inc v b) := by
  have h : ¬ b+1+k ≤ k := by omega
  have n : b+1+k ≠ j := by omega
  simp only [est,credit,debit,inc,if_neg n,if_neg h,Nat.add_zero,
    show b+1+k-(k+1)=b by omega,show b+1+k-k=b+1 by omega,Nat.cast_max]
  apply le_min
  · linarith only [le_max_right (shift v b : ℝ) (shift v (b+1) : ℝ)]
  linarith only [le_max_left (shift v b : ℝ) (shift v (b+1) : ℝ)]

def Encloses (k j z v b : ℕ) (r : ℕ → ℝ) : Prop :=
  (∀ i, i ≤ k → est k j z v b i ≤ (D:ℝ)*r i) ∧ 0 ≤ r (k+1)

lemma propagate {r : ℕ → ℝ} (lo : (l:ℝ) ≤ 8192*x) (hi : 8192*x ≤ (u:ℝ))
    (p : 0 < x) (hj : j ≤ k) (e : step k l u j z v b = true) (s : Encloses k j z v b r) :
    Encloses k j z v (b+1) (advance x k r) := by
  have w := (head lo hi p e).trans (div_le_div_of_nonneg_right (s.1 0 (by omega)) p.le)
  rw [mul_div_assoc] at w
  refine ⟨?_,by simp [advance]⟩
  intro i hi
  rw [advance,if_pos (show i < k+1 by omega),mul_add]
  by_cases a : i < k
  · rw [if_pos a,next]
    exact add_le_add (s.1 (i+1) a) w
  have ie : i = k := by omega
  subst i
  rw [if_neg (lt_irrefl k)]
  have m := mul_nonneg (show 0 ≤ (D:ℝ) by norm_num [D]) s.2
  apply (last hj).trans
  apply le_add_of_nonneg_of_le m
  rcases min_choice 0 (r 0 / x) with h|h
  · rw [h,mul_zero]
    exact min_le_left _ _
  rw [h]
  exact (min_le_right _ _).trans w


theorem sound (lo : (l:ℝ) ≤ 8192*x) (hi : 8192*x ≤ (u:ℝ)) (xp : 0<x)
    (hj : j ≤ k) (hy : (z:ℝ) ≤ (D:ℝ)*y) (valid : ok k l u j z v d = true) :
    RowPass x k (12*(k+1)) (compareRow y (pinRow j) 1 (pinRow 0)) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨e,dm⟩,steps⟩,done⟩ := valid
  let row := compareRow y (pinRow j) 1 (pinRow 0)
  have loop (b : ℕ) (hb : b ≤ d) : Encloses k j z v b ((advance x k)^[b] row) := by
    induction b with
    | zero =>
      rw [Function.iterate_zero_apply]
      constructor
      · intro i h
        simp only [est,debit,credit,e,zero_add,if_pos h,Nat.cast_add,row,compareRow,pinRow]
        norm_num [D] at hy
        split_ifs <;> norm_num [D] <;> linarith only [hy]
      simp [row,compareRow,pinRow,show k+1 ≠ j by omega]
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact propagate lo hi xp hj (every_ok steps hb) (ih (by omega))
  refine Shift.prolong xp ?_ dm
  intro i hi'
  have a := loop d le_rfl
  by_cases h : i ≤ k
  · have w := every_ok done (by omega : i<k+1)
    simp only [decide_eq_true_eq] at w
    exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (Nat.cast_le.mpr w)).trans (a.1 i h))
      (show (0:ℝ)<D by norm_num [D])
  rw [show i=k+1 by omega]
  exact a.2
end SharpT.Frontier.Nine.Ordering.Support.BandCheck.Pin

namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

open Middle
lemma small_fit {r : Seed} {l u : ℕ} (kp : 0 < k) (a : (l:ℝ) ≤ 8192*x) (b : 8192*x ≤ (u:ℝ))
    (ok : (root k l r.a && root k u r.b && root (k+1) l r.c && root (k+1) u r.d &&
     decide (0 < l ∧ r.c+1 ≤ r.a ∧ r.b+1 ≤ 2*r.c)) = true) : Fit (r.data k) k x := by
  simp only [root_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨p,q⟩,s⟩,t⟩,lpos,cd,bc⟩ := ok
  have up : 0 < u := by exact_mod_cast (show (0:ℝ)<u by linarith [show (0:ℝ)<l by positivity])
  have cp : 0 < r.c := by have h := s;rw [testRoot,decide_eq_true_eq] at h;exact h.1
  have dp' : 0 < r.d := by have h := t;rw [testRoot,decide_eq_true_eq] at h;exact h.1
  have a' : (l:ℝ)/8192 ≤ x := by linarith
  have b' : x ≤ (u:ℝ)/8192 := by linarith
  have pl : (0:ℝ)<l/8192 := by positivity
  have pu : (0:ℝ)<u/8192 := by positivity
  have xp := pl.trans_le a'
  have sk := Nat.succ_pos k
  obtain ⟨h1,h2⟩ := testRoot_sound kp lpos p
  obtain ⟨h3,h4⟩ := testRoot_sound kp up q
  obtain ⟨h5,h6⟩ := testRoot_sound sk lpos s
  obtain ⟨h7,h8⟩ := testRoot_sound sk up t
  let T := x/L x k
  let S := x/L x (k+1)
  have ht : Holds r.T T := probe_box (h1.trans (root_mono kp pl a')) ((root_mono kp xp b').trans h4)
  have hs : Holds r.S S := probe_box (h5.trans (root_mono sk pl a')) ((root_mono sk xp b').trans h8)
  have de : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have pos (v : ℕ) (vp : 0 < v) : 0 < probe v := by unfold probe scale18;positivity
  have low := log_gap_bounds kp pl h1 h6 (pos _ (by omega)) (by
    unfold probe
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cd) (by positivity))
  have high := log_gap_top kp pu h4 h7 (pos _ dp')
  have ib (v w : ℕ) (vp : 0 < v) : (bind v w).pos = true := by
    simp only [Box.pos,bind,decide_eq_true_eq]
    exact_mod_cast vp
  have yl := fourth_ok (((probe_exact r.a).div (probe_exact (r.c+1)) (ib _ _ (by omega))).sub one)
  have yr := third_ok (((probe_exact (r.b+1)).div (probe_exact r.d) (ib _ _ dp')).sub one)
  refine ⟨ht,hs,⟨yl.1.trans (mul_le_mul_of_nonneg_right (low.trans (gap_mono kp pl a')) dp.le),
    (mul_le_mul_of_nonneg_right ((gap_mono kp xp b').trans high) dp.le).trans yr.2⟩,?_,price_ok kp⟩
  have sp : 0 < S := div_pos xp (lp xp sk)
  have sm : S ≤ T := div_le_div_of_nonneg_left xp.le (lp xp kp) (grow xp kp).le
  have big : T ≤ 2*S := by
    have m : probe (r.b+1) ≤ 2*probe r.c := by
      unfold probe
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast bc) (by positivity)
    exact (((root_mono kp xp b').trans h4).trans m).trans
      (mul_le_mul_of_nonneg_left (h5.trans (root_mono sk pl a')) (by norm_num))
  have t0 : 0 ≤ T/S-1 := sub_nonneg.mpr ((one_le_div sp).mpr sm)
  have t1 : T/S-1 ≤ 1 := by linarith only [(div_le_iff₀ sp).mpr big]
  have loge : dg x k = log (1+(T/S-1)) := by rw [show 1+(T/S-1)=T/S by ring];exact log_ratio kp xp
  have H := hs.mul (half_ok ((ht.div hs (ib _ _ cp)).sub one) t0 t1 loge de)
  rw [show S*((T/S-1)/dg x k)=(T-S)/dg x k by rw [←mul_div_assoc,mul_sub,mul_div_cancel₀ _ sp.ne',mul_one]] at H
  exact H
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck.Small
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

variable {o : Info} {l u : ℕ}
open Shift
def hv (o : Info) (i : ℕ) : ℝ := (pct o i:ℝ)/100
def weight (o : Info) (k : ℕ) (x : ℝ) := scaled k x (fun j => hv o j.val)
def mix (o : Info) (k : ℕ) (x : ℝ) := mixed (weight o k x) (tiltE k x) len
def neg (o : Info) (k : ℕ) (x : ℝ) (i : ℕ) := -entry (mix o k x) i


lemma const_pos (e : 0<n) : (pt n).pos = true := by
  simp only [Box.pos,pt,D,decide_eq_true_eq]
  positivity
lemma valueH : Holds (H o i) (hv o i) := by
  simpa only [Nat.cast_ofNat,hv] using (point (pct o i)).div (point 100) (const_pos (by decide))
lemma valueLam : Holds (lam o i) (1-hv o i/3) := by
  simpa only [Nat.cast_ofNat] using one.sub ((valueH (o:=o) (i:=i)).div (point 3) (const_pos (by decide)))

lemma add_positive {p q : Box} (a : 0 ≤ p.lo) (b : 0 ≤ p.hi)
    (c : 0 ≤ q.inv.lo) (d : 0 ≤ q.inv.hi) : (unit.add (p.div q)).pos = true := by
  simp only [Box.pos,Box.add,Box.div,Box.mul,Box.floor,decide_eq_true_eq]
  apply add_pos_of_pos_of_nonneg (by norm_num [unit,pt,D])
  apply Int.ediv_nonneg _ (by norm_num [D])
  apply le_min <;> apply le_min <;> exact mul_nonneg (by assumption) (by assumption)

lemma valueFee (lo : (l:ℝ) ≤ 8192*x) (hi : 8192*x ≤ (u:ℝ)) :
    Holds (fee l u k) (price x k) := by
  have t : Holds (bind (l*10^18) (u*10^18)) (8192*x) := by
    norm_num [Holds,bind,D] <;> constructor <;> linarith
  have x' : Holds ((bind (l*10^18) (u*10^18)).div (pt 8192)) x := by
    convert t.div (point 8192) (const_pos (by decide)) using 1
    norm_num
  have q : Holds (rate l u) (1/(1+x)) := by
    refine one.div (one.add x') ?_
    apply add_positive
    · simp only [bind];positivity
    · simp only [bind];positivity
    · decide +kernel
    · decide +kernel
  have c : Holds ((pt 104).div (pt 100)) 1.04 := by
    convert (point 104).div (point 100) (const_pos (by decide)) using 1
    norm_num
  exact ((one.sub q).mul (pow_ok q k)).mul (c.sub q)

variable (a' : Ready (o.r.data k) k x)
include a'
lemma valW (h : i<k) : Holds (w o k i) (entry (weight o k x) i) := by
  have eq : entry (weight o k x) i = (1-hv o i/3)*(S k x^i/N k x) := by
    simp only [entry,dif_pos (show i<k+1 by omega),weight,scaled,if_pos h,coeff,raw,
      if_pos (show i<k+1 by omega),S,N]
  rw [eq]
  exact valueLam.mul ((sb a'.fit i).div (natm a'.fit) a'.np)

lemma valP (h : i<k) : Holds (p o k i) (neg o k x i) := by
  have eq : neg o k x i = (T k x^i/M k x - S k x^i/N k x)/dg x k -
      entry (weight o k x) i * (↑(i+1:ℕ):ℝ) := by
    simp only [neg,mix,entry,dif_pos (show i<k+1 by omega),mixed,tiltE,len,coeff,raw,
      if_pos h,if_pos (show i<k+1 by omega),T,S,M,N,Nat.cast_succ]
    ring
  rw [eq]
  exact ((((ta a'.fit i).div (mat a'.fit) a'.mp).sub
    ((sb a'.fit i).div (natm a'.fit) a'.np)).div a'.fit.2.2.1 a'.gd).sub ((valW a' h).smul (i+1))

lemma valL : Holds ((o.r.data k).L k) (mix o k x (Fin.last k)) := by
  rw [show mix o k x (Fin.last k) = C k x (Fin.last k) by
    simp [mix,weight,scaled,C,W,safeWeight,mixed]]
  exact a'.valL

lemma valC : Holds (mass o k) (second (weight o k x) len) := by
  have z : weight o k x (Fin.last k) = 0 := by simp [weight,scaled]
  have e := entry_sum (weight o k x) (fun i v => v*((i:ℝ)+1)^2)
  rw [z,zero_mul,add_zero] at e
  unfold second len
  rw [e]
  apply sum_box
  intro i h
  have cast : (↑((i+1:ℕ)^2):ℝ) = ((i:ℝ)+1)^2 := by push_cast <;> ring
  rw [←cast]
  exact (valW a' h).smul ((i+1)^2)

lemma valSig : Holds (sm o k) (∑ i,mix o k x i) := by
  have e := entry_sum (mix o k x) (fun _ v => v)
  have y : ∑ i,mix o k x i = mix o k x (Fin.last k) - ∑ i ∈ range k,neg o k x i := by
    simp only [neg,sum_neg_distrib,sub_neg_eq_add]
    exact e.trans (add_comm _ _)
  rw [y]
  exact (valL a').sub (sum_box fun i h => valP a' h)

lemma valRho (h : i<k) : Holds (rhoBox o k i) (rho (weight o k x) (mix o k x) i) := by
  rw [Fee.representation _ _ h]
  let m := k-1-i
  have q : Holds (total (fun j => (p o k j).mul (p o k (j+(i+1)))) m)
      (∑ j ∈ range m, neg o k x j*neg o k x (j+(i+1))) :=
    sum_box fun j hj => (valP a' (by unfold m at hj;omega : j<k)).mul
      (valP a' (by unfold m at hj;omega : j+(i+1)<k))
  exact ((((valC a').mul (valW a' h)).add ((valSig a').mul (valP a' h))).sub
    ((valL a').mul (valP a' (by unfold m;omega : m<k)))).add q
end SharpT.Frontier.Nine.Ordering.Support.BandCheck.Small
