import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree53_0 : Cell 53 434176 438272 := ⟨⟨1000000000000000000,1000347305947980737,999318465552639540,999661281658981509⟩,by decide +kernel⟩
theorem degree53_1 : Cell 53 438272 442368 := ⟨⟨1000347305947980737,1000690474998006015,999661281658981509,1000000000000000000⟩,by decide +kernel⟩
theorem cover53 : Cover 53 (8192*53) (8192*(53+1)) := (append (m:=438272) (single degree53_0) (single degree53_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
