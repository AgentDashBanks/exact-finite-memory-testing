import RelaxQuote
import RelaxSegment
import RelaxNode2x1808
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax.Node2x1808
open Real Grade AnyWindow
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
lemma Bridgez : Bridge.Inside c.zl.b c.zh.b (Bridge.Zside (show 1 < (1808:ℝ)/640 by norm_num)) := by
  apply Bridge.box_ok (le_refl (((1808:ℝ)/640)⁻¹)) (le_refl (((1808:ℝ)/640)⁻¹)) (le_refl (((1808:ℝ)/640)⁻¹)) (le_refl (((1808:ℝ)/640)⁻¹))
  norm_num [c,Bridge.val,Bridge.D,Nine.residual]
lemma Bridgex : Bridge.Inside c.xl.b c.xh.b (Bridge.Xside (show 1 < (1808:ℝ)/640 by norm_num)) := by
  apply Bridge.box_ok (le_refl ((1808:ℝ)/640)) (le_refl ((1808:ℝ)/640)) (le_refl ((0:ℝ))) (le_refl ((0:ℝ)))
  norm_num [c,Bridge.val,Bridge.D,Nine.residual]

theorem solved : Pair.Solved 1808 := by
  have priceOK := Pair.good (c:=c) (show 1 < (1808:ℝ)/640 by norm_num) Bridgez Bridgex 44555822 44555828 256197714 256197719
    (by unfold bracket; decide +kernel) (by unfold bracket; decide +kernel)
    (by unfold price; decide +kernel)
  have passed : Pair.Verified c := verified
  refine ⟨Pair.potential c,?_⟩
  exact Pair.accept priceOK passed
end SharpT.Frontier.Nine.Ordering.Support.Relax.Node2x1808
