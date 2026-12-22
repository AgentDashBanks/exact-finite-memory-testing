import RelaxQuote
import RelaxSegment
import RelaxNode2x1806
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax.Node2x1806
open Real Grade AnyWindow
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
lemma Bridgez : Bridge.Inside c.zl.b c.zh.b (Bridge.Zside (show 1 < (1806:ℝ)/640 by norm_num)) := by
  apply Bridge.box_ok (le_refl (((1806:ℝ)/640)⁻¹)) (le_refl (((1806:ℝ)/640)⁻¹)) (le_refl (((1806:ℝ)/640)⁻¹)) (le_refl (((1806:ℝ)/640)⁻¹))
  norm_num [c,Bridge.val,Bridge.D,Nine.residual]
lemma Bridgex : Bridge.Inside c.xl.b c.xh.b (Bridge.Xside (show 1 < (1806:ℝ)/640 by norm_num)) := by
  apply Bridge.box_ok (le_refl ((1806:ℝ)/640)) (le_refl ((1806:ℝ)/640)) (le_refl ((0:ℝ))) (le_refl ((0:ℝ)))
  norm_num [c,Bridge.val,Bridge.D,Nine.residual]

theorem solved : Pair.Solved 1806 := by
  have priceOK := Pair.good (c:=c) (show 1 < (1806:ℝ)/640 by norm_num) Bridgez Bridgex 44616360 44616367 256045560 256045566
    (by unfold bracket; decide +kernel) (by unfold bracket; decide +kernel)
    (by unfold price; decide +kernel)
  have passed : Pair.Verified c := verified
  refine ⟨Pair.potential c,?_⟩
  exact Pair.accept priceOK passed
end SharpT.Frontier.Nine.Ordering.Support.Relax.Node2x1806
