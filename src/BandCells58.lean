import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree58_0 : Cell 58 475136 479232 := ⟨⟨1000000000000000000,1000290615527859381,999428770751386219,999715960635939853⟩,by decide +kernel⟩
theorem degree58_1 : Cell 58 479232 483328 := ⟨⟨1000290615527859381,1000578053067026358,999715960635939853,1000000000000000000⟩,by decide +kernel⟩
theorem cover58 : Cover 58 (8192*58) (8192*(58+1)) := (append (m:=479232) (single degree58_0) (single degree58_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
