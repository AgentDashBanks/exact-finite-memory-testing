import Frontier.IntContinuity
import Frontier.IntCorner
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {p : ℝ}

theorem integer_aux (hm : 4≤m) (hp : 1/2<p) (ph : p<1) (ho : odds p=↑(m+1:ℕ)) :
    exponent p = endpoint (m+1) ∧ ContinuousAt exponent p ∧ ¬DifferentiableAt ℝ exponent p := by
  let k := m+1
  let q := 1-p
  let a := p*q^k
  have pr : 0<p := by linarith
  have hq : 0<q := by unfold q;linarith
  have ap : 0<a := by unfold a;positivity
  have hk : 5≤k := by unfold k;omega
  have kp : 0<k := by omega
  have xl : (5:ℝ)≤k := by exact_mod_cast hk
  have xp : (0:ℝ)<k := by positivity
  have e : (k:ℝ)*q=p := ((div_eq_iff hq.ne').mp ho).symm
  have eq : ((k:ℝ)+1)*q=1 := by rw [add_mul,e,one_mul];unfold q;ring
  have t : ((k:ℝ)+1)*a ≤ 0.008 := tiny hk eq hq pr ph.le
  obtain ⟨r,l,h,g⟩ := root_near hk ap t
  obtain ⟨hr,cl,hi,lo⟩ := root_control ap t l h
  have g' : (1-r)*r^k=p*q^k := g
  obtain ⟨u,v,first,second,lt⟩ := twoSupports hm hp ph (by rw [ho];push_cast <;> rfl)
    (show a=p*(1-p)^(m+1) from rfl) hr h g' cl lo hi
  have less : q<r := by
    have : q<1/2 := by unfold q;linarith
    have : a ≤ 0.008 := by nlinarith
    linarith
  have fit : p*L (k:ℝ)⁻¹ k=r := root_fit kp pr hq (by unfold q;ring)
    (by rw [←div_eq_mul_inv,div_eq_iff xp.ne',mul_comm];exact e.symm) less g'
  have b : base k r p = endpoint k := by
    unfold base endpoint
    rw [ho,constantCenter pr hq hr h g',←fit,log_mul pr.ne' (lp (inv_pos.mpr xp) kp).ne']
    dsimp only [k]
    ring
  have low : base k r p ≤ exponent p := by
    rw [b,←fromRight kp]
    exact AnyWindow.achievable hp ph e (by omega) le_rfl (by linarith)
  obtain ⟨val,corner,high⟩ := conclude pr ph (by rw [ho];positivity) ho low first second lt
  have value := val.trans b
  refine ⟨value,?_,corner⟩
  apply tendsto_order.mpr
  exact ⟨fun y hy => lowerLimit (by omega) hp ph ho y (by rw [←value];exact hy),high⟩

theorem integer_odds (k : ℕ) (hk : 5≤k) :
    let p := (k:ℝ)/(k+1)
    exponent p = (log k+log (L (k:ℝ)⁻¹ k))/2 ∧
    ContinuousAt exponent p ∧ ¬DifferentiableAt ℝ exponent p := by
  have v : (5:ℝ)≤k := by exact_mod_cast hk
  have l : (0:ℝ)<k+1 := by linarith
  have hp : (1:ℝ)/2 < k/(k+1:ℝ) := (lt_div_iff₀ l).mpr (by linarith)
  have ph : (k:ℝ)/(k+1)<1 := (div_lt_one l).mpr (by linarith)
  have ho : odds ((k:ℝ)/(k+1))=k := by
    unfold odds
    rw [div_eq_iff (sub_pos.mpr ph).ne']
    field_simp
    <;> ring
  cases k with
  | zero => omega
  | succ m => exact integer_aux (by omega) hp ph ho
#print axioms integer_odds

end SharpT.Frontier.Integers
