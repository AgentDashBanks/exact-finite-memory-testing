import SupportLogCells
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
lemma left_gap (hp : 0 < k) {T S : ℝ} (sp : 0 < S) (st : S ≤ T)
    (a : mass k T ≤ x) (b : x ≤ mass (k+1) S) (xp : 0 < x) :
    cubic (T/S-1)-(T/S-1)^4/4 ≤ dg x k := by
  apply log_gap_bounds hp xp _ _ sp st
  · exact compare_mass hp (sp.le.trans st) (div_pos xp (lp xp hp)).le
      (by unfold mass;rw [power_total xp hp];exact a)
  exact compare_mass (Nat.succ_pos k) (div_pos xp (lp xp (Nat.succ_pos k))).le sp.le
    (by unfold mass;rw [power_total xp (Nat.succ_pos k)];exact b)

lemma right_gap (hp : 0 < k) {T S : ℝ} (sp : 0 < S) (tp : 0 < T)
    (a : x ≤ mass k T) (b : mass (k+1) S ≤ x) (xp : 0 < x) :
    dg x k ≤ cubic (T/S-1) := by
  apply log_gap_top hp xp _ _ sp
  · exact compare_mass hp (div_pos xp (lp xp hp)).le tp.le
      (by unfold mass;rw [power_total xp hp];exact a)
  exact compare_mass (Nat.succ_pos k) sp.le (div_pos xp (lp xp (Nat.succ_pos k))).le
    (by unfold mass;rw [power_total xp (Nat.succ_pos k)];exact b)

theorem slope_anti {z : ℝ} (hp : 0 < k) (xp : 0 < x) (le : x ≤ z) :
    slope z k ≤ slope x k := by
  have zp := xp.trans_le le
  have fp : 0 < df x k := sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) hp)
      (grow (inv_pos.mpr xp) hp))
  have gp : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp hp) (grow xp hp))
  have g := gap_mono hp xp le
  have f : df z k ≤ df x k := gap_mono hp (inv_pos.mpr zp) (one_div_le_one_div_of_le xp le
    |> fun a => by simpa using a)
  exact (div_le_div_of_nonneg_right f (gp.le.trans g)).trans
    (div_le_div_of_nonneg_left fp.le gp g)

theorem slope2 (u : 2 ≤ x) : 0.2099 ≤ dg x 2 ∧ slope x 2 ≤ 0.317 := by
  have g : 0.2099 ≤ dg 2 2 := by
    refine le_trans ?_ (left_gap (by decide : 0 < 2) (T:=1) (S:=0.81053572) ?_ ?_ ?_ ?_ ?_)
    all_goals norm_num [cubic,mass,sum_range_succ]
  have f : df 2 2 ≤ 0.06642 := by
    change dg (2:ℝ)⁻¹ 2 ≤ _
    refine le_trans (right_gap (by decide : 0 < 2) (T:=0.36602541) (S:=0.34250803) ?_ ?_ ?_ ?_ ?_) ?_
    all_goals norm_num [cubic,mass,sum_range_succ]
  refine ⟨g.trans (gap_mono (by decide) (by norm_num) u),
    (slope_anti (by decide) (by norm_num) u).trans ?_⟩
  change df 2 2 / dg 2 2 ≤ 0.317
  rw [div_le_iff₀ (by linarith only [g] : 0 < dg 2 2)]
  linarith only [f,g]

theorem slope3 (u : 3 ≤ x) : 0.1185 ≤ dg x 3 ∧ slope x 3 ≤ 0.08 := by
  have g : 0.1185 ≤ dg 3 3 := by
    refine le_trans ?_ (left_gap (by decide : 0 < 3) (T:=1) (S:=0.88817967) ?_ ?_ ?_ ?_ ?_)
    all_goals norm_num [cubic,mass,sum_range_succ]
  have f : df 3 3 ≤ 0.009263 := by
    change dg (3:ℝ)⁻¹ 3 ≤ _
    refine le_trans (right_gap (by decide : 0 < 3) (T:=0.25307659) (S:=0.25074337) ?_ ?_ ?_ ?_ ?_) ?_
    all_goals norm_num [cubic,mass,sum_range_succ]
  refine ⟨g.trans (gap_mono (by decide) (by norm_num) u),
    (slope_anti (by decide) (by norm_num) u).trans ?_⟩
  change df 3 3 / dg 3 3 ≤ 0.08
  rw [div_le_iff₀ (by linarith only [g] : 0 < dg 3 3)]
  linarith only [f,g]

end SharpT.Frontier.Nine.Ordering.Support.Middle
