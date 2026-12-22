import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree37_0 : Cell 37 303104 307200 := ⟨⟨1000000000000000000,1000705232315947631,998627524401576263,999319560666257388⟩,by decide +kernel⟩
theorem degree37_1 : Cell 37 307200 309248 := ⟨⟨1000705232315947631,1001053416469585696,999319560666257388,999661206759302406⟩,by decide +kernel⟩
theorem degree37_2 : Cell 37 309248 311296 := ⟨⟨1001053416469585696,1001398708406935531,999661206759302406,1000000000000000000⟩,by decide +kernel⟩
theorem cover37 : Cover 37 (8192*37) (8192*(37+1)) := (append (m:=309248) (append (m:=307200) (single degree37_0) (single degree37_1)) (single degree37_2))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
