import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree57_0 : Cell 57 466944 471040 := ⟨⟨1000000000000000000,1000300784533256446,999408963877775786,999706139231433460⟩,by decide +kernel⟩
theorem degree57_1 : Cell 57 471040 475136 := ⟨⟨1000300784533256446,1000598225070815588,999706139231433460,1000000000000000000⟩,by decide +kernel⟩
theorem cover57 : Cover 57 (8192*57) (8192*(57+1)) := (append (m:=471040) (single degree57_0) (single degree57_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
