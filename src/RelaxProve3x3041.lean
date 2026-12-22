import RelaxQuote
import RelaxSegment
import RelaxNode3x3041
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax.Node3x3041
open Real Grade AnyWindow
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
lemma Bridgez : Bridge.Inside c.zl.b c.zh.b (Bridge.Zside (show 1 < (3041:ℝ)/864 by norm_num)) := by
  apply Bridge.box_ok (le_refl (((3041:ℝ)/864)⁻¹)) (le_refl (((3041:ℝ)/864)⁻¹)) (le_refl (((3041:ℝ)/864)⁻¹)) (le_refl (((3041:ℝ)/864)⁻¹))
  norm_num [c,Bridge.val,Bridge.D,Nine.residual]
lemma Bridgex : Bridge.Inside c.xl.b c.xh.b (Bridge.Xside (show 1 < (3041:ℝ)/864 by norm_num)) := by
  apply Bridge.box_ok (le_refl ((3041:ℝ)/864)) (le_refl ((3041:ℝ)/864)) (le_refl ((0:ℝ))) (le_refl ((0:ℝ)))
  norm_num [c,Bridge.val,Bridge.D,Nine.residual]
lemma Fifthz : Fifth.Inside c.zl.w c.zh.w (Fifth.Zside (show 1 < (3041:ℝ)/864 by norm_num)) := by
  apply Fifth.box_ok (le_refl (((3041:ℝ)/864)⁻¹)) (le_refl (((3041:ℝ)/864)⁻¹)) (le_refl (((3041:ℝ)/864)⁻¹)) (le_refl (((3041:ℝ)/864)⁻¹))
  norm_num [c,Fifth.val,Fifth.D,AnyWindow.total,Finset.sum_range_succ]
lemma Fifthx : Fifth.Inside c.xl.w c.xh.w (Fifth.Xside (show 1 < (3041:ℝ)/864 by norm_num)) := by
  apply Fifth.box_ok (le_refl ((3041:ℝ)/864)) (le_refl ((3041:ℝ)/864)) (le_refl ((0:ℝ))) (le_refl ((0:ℝ)))
  norm_num [c,Fifth.val,Fifth.D,AnyWindow.total,Finset.sum_range_succ]
lemma fitz : Triple.Fits c.zl c.zh (Fifth.Zside (show 1 < (3041:ℝ)/864 by norm_num)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,u,v⟩ := Bridgez
  exact ⟨Fifthz,a,b,u,v⟩
lemma fitx : Triple.Fits c.xl c.xh (Fifth.Xside (show 1 < (3041:ℝ)/864 by norm_num)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,u,v⟩ := Bridgex
  exact ⟨Fifthx,a,b,u,v⟩

theorem solved : Triple.Solved 3041 := by
  have priceOK := Triple.good (c:=c) (show 1 < (3041:ℝ)/864 by norm_num) fitz fitx 6813286 6813292 130684632 130684637
    (by unfold bracket; decide +kernel) (by unfold bracket; decide +kernel)
    (by unfold price; decide +kernel)
  have passed : Triple.Verified c := verified
  refine ⟨Triple.potential c,?_⟩
  exact Triple.accept priceOK passed
end SharpT.Frontier.Nine.Ordering.Support.Relax.Node3x3041
