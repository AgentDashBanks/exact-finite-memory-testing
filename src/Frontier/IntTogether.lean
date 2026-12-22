import Frontier.IntBig
import Frontier.IntSmall
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {p q r : ℝ}
def bill (m : ℕ) (P B x : ℝ) := rate m P B (fees m x B)
def base (k : ℕ) (r p : ℝ) := (log (odds p)-log p-center k p (1-p) r)/2

lemma applyBound (hm : 4≤m) (hp : 1/2<p) (ph : p<1) (e : x*(1-p)=p) (xl : 2≤x)
    (hr : 0<r) (hl : r<1) (cl : ((m+1:ℕ):ℝ)*((1-r)/r)<1)
    (bp : 0<b) (pp : 0≤P) (bb : 0≤B)
    (hB : -row (m+1) x m ≤ B) (hP : ((m:ℝ)+2)*P ≤ row (m+1) x (m+2))
    (short : ∀ i : ℕ, 0 < i → i<m+1 → center (m+1) p (1-p) r - p*(1-p)^i ≤ b*bill m P B x i)
    (long : center (m+1) p (1-p) r / factor (m+1) r ≤ b*P) :
    exponent p ≤ Bridge.value x (-log p-center (m+1) p (1-p) r) (big (m+1) x) b := by
  let k := m+1
  let A := -log p-center k p (1-p) r
  let K := max 0 (center k p (1-p) r) / factor k r+b*B
  have xp : 0<x := by linarith
  have pr : 0<p := by linarith
  have lng (i : ℕ) (h : k < i) :
      center k p (1-p) r / factor k r ≤ b*bill m P B x i ∧ 0≤ b*bill m P B x i := by
    change m+1 < i at h
    simpa [bill,rate,h,show i≠m by omega,k] using And.intro long (mul_nonneg bp.le pp)
  have cost (w : Word) (n : ℕ) (hw : Lad w) (live : Live w n) :
      log (Z w x⁻¹ n)-n*A-b*(log (Z w x n)-n*big k x) ≤ K := by
    have y := smallLaw pr (sub_pos.mpr ph) (by ring) (show p*x⁻¹=1-p by
      rw [←div_eq_mul_inv,div_eq_iff xp.ne',mul_comm];exact e.symm)
      hr hl cl (fun i => b*bill m P B x i)
      (by simp [bill,rate,fees,fine,neutral])
      (fun i h l => ⟨short i h l,by
        apply mul_nonpos_of_nonneg_of_nonpos bp.le
        unfold bill rate fees
        split_ifs <;> first | omega | linarith | exact neg_nonpos.mpr (le_max_left _ _)⟩)
      lng hw live
    have v := bigLaw hm xp bb pp (fun i => show 0≤fees m x B i from le_max_left _ _)
      (feesValid hm hB hP) hw live
    change debit w (bill m P B x) n - B ≤ log (Z w x n)-n*big k x at v
    unfold debit at v y
    rw [← mul_sum] at y
    dsimp only [A,K,k] at *
    linarith only [y,mul_le_mul_of_nonneg_left v bp.le]
  apply Bridge.upper hp ph e xl bp.le
  intro w n hw live hn
  by_contra! z
  have pos := sub_pos.mpr z
  obtain ⟨j,hj⟩ := exists_nat_gt (K / (log (Z w x⁻¹ n)-n*A-b*(log (Z w x n)-n*big k x)))
  obtain ⟨_,_,v,hv,l,a,c,_⟩ := times_has xp (pack_of xp hw live) j
  have u := congrArg log a
  have g := congrArg log c
  simp only [gain,inv_inv, log_exp,
    log_mul (pow_pos xp _).ne' (Z_pos l (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos l xp.le).ne',
    log_mul (pow_pos xp _).ne' (Z_pos live (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos live xp.le).ne',log_pow,log_inv] at u g
  have t := cost v _ hv l
  rw [Nat.cast_mul] at t
  change 0 < log (Z w x⁻¹ n)-n*A-b*(log (Z w x n)-n*big k x) at pos
  rw [Nat.cast_mul] at u g
  linarith only [t,u,congrArg (b*·) g,(div_lt_iff₀ pos).mp hj]

end SharpT.Frontier.Integers
