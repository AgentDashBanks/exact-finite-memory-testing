import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree52_0 : Cell 52 425984 430080 := ⟨⟨1000000000000000000,1000360623858467796,999292591603755234,999648461516141735⟩,by decide +kernel⟩
theorem degree52_1 : Cell 52 430080 434176 := ⟨⟨1000360623858467796,1000716874120554849,999648461516141735,1000000000000000000⟩,by decide +kernel⟩
theorem cover52 : Cover 52 (8192*52) (8192*(52+1)) := (append (m:=430080) (single degree52_0) (single degree52_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
