import Frontier.BridgePath
import Frontier.BridgeUpper
import Frontier.BridgeChord
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

variable {x : ℝ}
theorem params2 (l : 2 ≤ x) (u : x ≤ 2.000004) (xp : 1 < x) :
    Params Two.cfg (Zside xp) (Xside xp) (R x⁻¹) (R x) (chord x) 316125000 316149000 := by
  have p := zero_lt_one.trans xp
  obtain ⟨a,b⟩ := Two.boxes l u xp
  obtain ⟨lo,hi⟩ := beta_bounds l u
  refine ⟨a,b,R_pos (inv_pos.mpr p),R_pos p,(root_bounds a).1,(root_bounds b).2.1,lo,hi,?_,
    fun _ => ⟨rfl,rfl⟩⟩
  change log (U x⁻¹)-f x=chord x*(log (U x)-g x)
  unfold chord
  exact (div_mul_cancel₀ _ (gap_pos p).ne').symm

theorem params3 (l : 2.9999999 ≤ x) (u : x ≤ 3.0000001) (xp : 1 < x) (b : ℕ) :
    Params Three.cfg (Zside xp) (Xside xp) (U x⁻¹) (U x) (val b) b b := by
  have p := zero_lt_one.trans xp
  obtain ⟨a,c⟩ := Three.boxes l u xp
  refine ⟨a,c,Upos (inv_pos.mpr p),Upos p,(root_bounds a).2.2.1,(root_bounds c).2.2.2,
    le_rfl,le_rfl,?_,?_⟩
  · simp [Zside,Xside]
  · intro h; cases h

lemma at_two (v : Ledger Two.cfg Two.f Two.g Two.h0 316125000 316149000)
    (l : 2 ≤ x) (u : x ≤ 2.000004) : Support x := by
  have xp : 1 < x := by linarith
  obtain ⟨K,h⟩ := bounded (params2 l u xp) v rfl rfl
  exact support_of_bounded (by linarith : 0 < x) (K:=K) (fun s n _ g => h s n g)

lemma at_three {b h : ℕ} (v : Ledger Three.cfg Three.f Three.g h b b) :
    touches (val b) := by
  have o : ContinuousAt odds (3/4) := by
    unfold odds
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have r := o.tendsto
  rw [odds75] at r
  filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)/2 < 3/4),
    gt_mem_nhds (by norm_num : (3:ℝ)/4<1),
    r.eventually (lt_mem_nhds (by norm_num : (2.9999999:ℝ)<3)),
    r.eventually (gt_mem_nhds (by norm_num : (3:ℝ)<3.0000001))] with p pl ph a c
  change 2.9999999 < odds p at a
  change odds p < 3.0000001 at c
  have xp : 1 < odds p := by linarith
  obtain ⟨K,w⟩ := bounded (params3 a.le c.le xp b) v rfl rfl
  have ub : Fixed (odds p) (log (U (odds p)⁻¹)) (log (U (odds p))) (val b) :=
    fromBound (zero_lt_one.trans xp) (K:=K) w
  have e : odds p*(1-p)=p := div_mul_cancel₀ _ (by linarith)
  apply (upper pl ph e (by linarith) (valpos _) ub).trans
  unfold base3 room value
  exact le_of_eq (by ring)

end SharpT.Frontier.Nine.Bridge
