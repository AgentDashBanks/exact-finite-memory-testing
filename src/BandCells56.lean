import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree56_0 : Cell 56 458752 462848 := ⟨⟨1000000000000000000,1000311496814460847,999388108734100428,999695799487639857⟩,by decide +kernel⟩
theorem degree56_1 : Cell 56 462848 466944 := ⟨⟨1000311496814460847,1000619471859986235,999695799487639857,1000000000000000000⟩,by decide +kernel⟩
theorem cover56 : Cover 56 (8192*56) (8192*(56+1)) := (append (m:=462848) (single degree56_0) (single degree56_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
