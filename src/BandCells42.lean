import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree42_0 : Cell 42 344064 348160 := ⟨⟨1000000000000000000,1000549559527582120,998926973936550108,999467510720434197⟩,by decide +kernel⟩
theorem degree42_1 : Cell 42 348160 352256 := ⟨⟨1000549559527582120,1001090974321192836,999467510720434197,1000000000000000000⟩,by decide +kernel⟩
theorem cover42 : Cover 42 (8192*42) (8192*(42+1)) := (append (m:=348160) (single degree42_0) (single degree42_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
