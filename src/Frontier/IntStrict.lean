import Frontier.IntTogether
import Frontier.IntBudget
import Frontier.IntRoot
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {p q r a coef : ℝ}

lemma strictShort (hm : 4≤m) (hp : 0<p) (hq : 0<q) (qp : q≤1)
    (e : ((m:ℝ)+2)*q=1) (eq : a=p*q^(m+1))
    (hb : 0<coef) (bh : coef≤1.04)
    (low : center (m+1) p q r < 1.02*a)
    (hi : 0 < i) (il : i<m+1) :
    center (m+1) p q r - p*q^i <
      slope m a coef * bill m (prize m) (fee m) (m+1:ℝ) i := by
  have mp : (4:ℝ)≤m := by exact_mod_cast hm
  have ap : 0<a := by rw [eq];positivity
  obtain ⟨h1,h2,h3⟩ := algebra mp bh
  unfold bill rate
  by_cases v : i=m
  · subst i
    rw [if_pos rfl]
    have d := pows hq qp hp e eq (i:=m) (n:=1) (by omega)
    rw [pow_one] at d
    unfold slope fee
    linarith only [low,d,mul_lt_mul_of_pos_left h1 ap]
  rw [if_neg v,if_neg (by omega : ¬ m+1 < i)]
  have b : 0≤slope m a coef := by unfold slope;positivity
  obtain ⟨c,g⟩ := charge_short hm hi (show i<m by omega)
  by_cases w : i+1=m
  · have d := pows hq qp hp e eq (i:=i) (n:=2) (by omega)
    have u := mul_le_mul_of_nonneg_left (c w) b
    unfold slope at *
    linarith only [low,d,u,mul_lt_mul_of_pos_left h2 ap]
  have d := pows hq qp hp e eq (i:=i) (n:=3) (by omega)
  have u := mul_le_mul_of_nonneg_left g b
  unfold slope at *
  linarith only [low,d,u,mul_lt_mul_of_pos_left h3 ap]

lemma constantCenter (hp : 0<p) (hq : 0<q) (hr : 0<r) (hl : r<1)
    (eq : (1-r)*r^k = p*q^k) : center k p q r = -log r := by
  simp [center,←eq,log_mul (sub_pos.mpr hl).ne' (pow_pos hr k).ne',log_pow]

lemma sharpAt (hm : 4≤m) (hp : 0<p) (hq : 0<q) (qp : q≤1)
    (e : ((m:ℝ)+2)*q=1) (eq : a=p*q^(m+1))
    (hb : 1.03≤coef) (bh : coef≤1.04)
    (hr : 0<r) (hl : r<1) (root : (1-r)*r^(m+1)=p*q^(m+1))
    (low : -log r < 1.02*a)
    (hi : -log r / factor (m+1) r < 1.03*a) :
    (∀ i : ℕ, 0 < i → i<m+1 → center (m+1) p q r - p*q^i <
      slope m a coef * bill m (prize m) (fee m) (m+1:ℝ) i) ∧
    center (m+1) p q r / factor (m+1) r < slope m a coef * prize m := by
  constructor
  · exact fun _ => strictShort hm hp hq qp e eq (by linarith) bh
      (by rwa [constantCenter hp hq hr hl root])
  rw [constantCenter hp hq hr hl root,prize,slope]
  have ap : 0<a := by rw [eq];positivity
  apply hi.trans_le
  have z : 0 < ((m:ℝ)+2)^2 := by positivity
  rw [mul_one_div,mul_div_cancel_right₀ _ z.ne']
  exact mul_le_mul_of_nonneg_right hb ap.le

end SharpT.Frontier.Integers
