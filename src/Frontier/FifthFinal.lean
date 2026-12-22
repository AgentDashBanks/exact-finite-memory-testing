import Frontier.FifthPath
import Frontier.FifthBoxes
import Frontier.FifthDerivative
import Frontier.FifthReduce
import Frontier.BridgeUpper
noncomputable section
namespace SharpT.Frontier.Nine.Fifth
open Real Grade Filter Topology

variable {x : ℝ}
lemma params (l : 3.99999999 ≤ x) (u : x ≤ 4.00000001) (xp : 1 < x) (b : ℕ) :
    Params Four.cfg (Zside xp) (Xside xp) (W x⁻¹) (W x) (val b) b b := by
  have p := zero_lt_one.trans xp
  obtain ⟨a,c⟩ := boxes l u xp
  have a' : val Four.cfg.zL.r ≤ W x⁻¹ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩ := a
    exact m
  have c' : W x ≤ val Four.cfg.xH.r := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩ := c
    exact m
  exact ⟨a,c,wp (inv_pos.mpr p),wp p,a',c',le_rfl,le_rfl,rfl,rfl⟩

lemma at_four {b h : ℕ} (v : Ledger Four.cfg Four.f Four.g h b b) :
    touches (val b) := by
  have o : ContinuousAt odds (4/5) := by
    unfold odds
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have r := o.tendsto
  rw [odds80] at r
  filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)/2 < 4/5),
    gt_mem_nhds (by norm_num : (4:ℝ)/5<1),
    r.eventually (lt_mem_nhds (by norm_num : (3.99999999:ℝ)<4)),
    r.eventually (gt_mem_nhds (by norm_num : (4:ℝ)<4.00000001))] with p pl ph a c
  change 3.99999999 < odds p at a
  change odds p < 4.00000001 at c
  have xp : 1 < odds p := by linarith
  obtain ⟨K,w⟩ := bounded (params a.le c.le xp b) v rfl rfl
  have ub : Bridge.Fixed (odds p) (log (W (odds p)⁻¹)) (log (W (odds p))) (val b) :=
    Bridge.fromBound (zero_lt_one.trans xp) (K:=K) w
  have e : odds p*(1-p)=p := div_mul_cancel₀ _ (by linarith)
  apply (Bridge.upper pl ph e (by linarith) (valpos _) ub).trans
  unfold base room Bridge.value
  exact le_of_eq (by ring)

theorem first_support : touches (1/50) := by
  have h := at_four (b:=20000000) (h:=Four.h0) ⟨Four.bounds,Four.pay0⟩
  rwa [show val 20000000 = 1/50 by norm_num [val,D]] at h
theorem second_support : touches (9/250) := by
  have h := at_four (b:=36000000) (h:=Four.h1) ⟨Four.bounds,Four.pay1⟩
  rwa [show val 36000000 = 9/250 by norm_num [val,D]] at h
theorem corner80 : ¬ DifferentiableAt ℝ exponent (4/5) := by
  intro h
  have d := (base_smooth.sub h).hasDerivAt
  have flat (b : ℝ) (hb : touches b) :
      deriv (base - exponent) (4/5)+b/2*(5/2)=0 := by
    have m : IsLocalMin (fun t => (base-exponent) t + b/2*room t) (4/5) := by
      filter_upwards [hb] with t ht
      change base (4/5)-exponent (4/5)+b/2*room (4/5) ≤ base t-exponent t+b/2*room t
      rw [room_zero]
      linarith only [endpoint_lower,ht]
    exact m.hasDerivAt_eq_zero (d.add (room_rate.const_mul (b/2)))
  linarith only [flat _ first_support,flat _ second_support]
theorem value80 : exponent (4/5) = (log 4 + log (W (4:ℝ)⁻¹))/2 := by
  have m := first_support
  unfold touches at m
  have h := m.self_of_nhds
  rw [room_zero,mul_zero,add_zero] at h
  simpa [base,odds80] using le_antisymm h endpoint_lower
#print axioms corner80
#print axioms value80

end SharpT.Frontier.Nine.Fifth
