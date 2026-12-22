import Frontier.Packet
import Frontier.Limited
import SharpT.Exact
noncomputable section
namespace SharpT.Frontier
open Real Finset Grade Filter Topology
variable {x p a b c : ℝ} {N n : ℕ}

theorem machine (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (xp : 0 < x) (hc : 1 ≤ c) (l : Pack x n a b c) (h : 2*(n+1) ≤ N) :
    a - log (n+1:ℝ) - log c + log p ≤ -log (OPT p N) := by
  obtain ⟨s,hs,live,sa,sb,r⟩ := l
  let A := gain s x
  let V := gain s x⁻¹
  let d := c / exp b
  let B := fun i : ℕ => (i+1:ℝ)*d*V i
  have cp := zero_lt_one.trans_le hc
  have dp : 0 < d := by unfold d; positivity
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have z := inv_pos.mpr xp
  have eq : p*x⁻¹=1-p := by rw [← div_eq_mul_inv,div_eq_iff xp.ne']; linarith
  have ca (i : ℕ) (_hi : i ≤ n) : (1-p)*A i - p*Limited.backSum s A i ≤ 1 := by
    rcases Nat.eq_zero_or_pos i with hi|hi
    · simp [hi,A,Limited.backSum,Limited.fall]; linarith
    change (1-p)*gain s x i-p*tailSum (gain s x) i (s i) ≤ 1
    rw [gain_eq xp hs hi,← mul_assoc,mul_comm (1-p),e,sub_self]; norm_num
  have cb (i : ℕ) (hi : i ≤ n) : p ≤ p*B i - (1-p)*Limited.backSum s B i := by
    have v : 1 ≤ d*V i := by
      unfold d V
      rw [div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),one_mul]
      exact r i hi
    rcases Nat.eq_zero_or_pos i with i0|i0
    · subst i
      simp only [B,Limited.backSum,Limited.fall,Nat.zero_sub,sub_self,mul_zero,sub_zero,Nat.cast_zero,
        zero_add,one_mul]
      exact le_mul_of_one_le_right hp0.le v
    have t : tailSum B i (s i) ≤ (i*d)*tailSum V i (s i) := by
      apply tail_mono (hs i)
      intro j _ hj
      have l : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
      have vj : 0 < V j := gain_pos z (live_le live (by omega : j ≤ n))
      unfold B
      gcongr
    have u : p*V i=(1-p)*tailSum V i (s i) := by
      unfold V
      rw [gain_eq z hs i0,← mul_assoc,eq]
    change p ≤ p*((i+1:ℝ)*d*V i) - (1-p)*tailSum B i (s i)
    linarith only [mul_le_mul_of_nonneg_left t hq.le,mul_le_mul_of_nonneg_left v hp0.le,
      congrArg ((i*d)*·) u]
  have bl : B n=(n+1:ℝ)*c := by
    unfold B V d
    rw [sb,mul_assoc,div_mul_cancel₀ _ (exp_pos b).ne']
  have ap : 0 < A n := gain_pos xp live
  have bp : 0 < B n := by rw [bl]; positivity
  have opt := Limited.attain A B n h hp hp1 (by norm_num : (0:ℝ)≤1) ap bp.le ca cb
  rw [one_mul,bl,show A n=exp a from sa] at opt
  have pos := (exp_pos _).trans_le (OPT_ge hp hp1 (show 1 ≤ N by omega))
  have t := log_le_log pos opt
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) cp.ne',
    log_mul hp0.ne' (exp_pos _).ne',log_exp] at t
  linarith

def Ach (p r : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, r/2 - ε ≤ -log (OPT p N)/N

theorem pack_rate (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (xp : 0 < x) (l : Has x n a b) (hb : b ≤ 0) (hn : 0 < n)
    {r : ℝ} (hr : 0 ≤ r) (ha : n*r ≤ a) : Ach p r := by
  obtain ⟨c,hc,k⟩ := l
  intro ε hε
  let d := (2*n+2:ℝ)*r/2 + log c - log p
  have bound := isLittleO_log_id_atTop.bound (show 0 < ε/2 by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound,eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*d/ε)] with N hl hN hd
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  simp only [Real.norm_eq_abs,id,abs_of_pos np] at hl
  let j := (N/2-1)/n
  have h1 : j*n ≤ N/2-1 := Nat.div_mul_le_self _ _
  have h2 : N/2-1 < (j+1)*n := by
    exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at h2
  have h := machine hp hp1 e xp hc (times_pack xp hc k hb j) (show 2*(j*n+1) ≤ N by omega)
  have hi : (N:ℝ) ≤ 2*((j:ℝ)*n)+2*n+2 := by exact_mod_cast (show N ≤ 2*(j*n)+2*n+2 by omega)
  have l1 := log_le_log (by positivity : 0 < ((j*n:ℕ):ℝ)+1)
    (show ((j*n:ℕ):ℝ)+1 ≤ N by exact_mod_cast (show j*n+1 ≤ N by omega))
  have t := (div_le_iff₀ hε).mp hd
  unfold d at t
  rw [le_div_iff₀ np]
  linarith only [h,l1,t,hl,le_abs_self (log N),mul_le_mul_of_nonneg_right hi hr,
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg j)]
end SharpT.Frontier
