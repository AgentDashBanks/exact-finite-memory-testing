import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree44_0 : Cell 44 360448 364544 := ⟨⟨1000000000000000000,1000501427627462355,999019874178984722,999513454306603607⟩,by decide +kernel⟩
theorem degree44_1 : Cell 44 364544 368640 := ⟨⟨1000501427627462355,1000995739738149578,999513454306603607,1000000000000000000⟩,by decide +kernel⟩
theorem cover44 : Cover 44 (8192*44) (8192*(44+1)) := (append (m:=364544) (single degree44_0) (single degree44_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
