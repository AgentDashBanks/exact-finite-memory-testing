import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree45_0 : Cell 45 368640 372736 := ⟨⟨1000000000000000000,1000479699345048980,999061864281019685,999534227759281820⟩,by decide +kernel⟩
theorem degree45_1 : Cell 45 372736 376832 := ⟨⟨1000479699345048980,1000952733185955619,999534227759281820,1000000000000000000⟩,by decide +kernel⟩
theorem cover45 : Cover 45 (8192*45) (8192*(45+1)) := (append (m:=372736) (single degree45_0) (single degree45_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
