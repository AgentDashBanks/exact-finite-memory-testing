import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree51_0 : Cell 51 417792 421888 := ⟨⟨1000000000000000000,1000374722838222085,999265215862244520,999634899530438193⟩,by decide +kernel⟩
theorem degree51_1 : Cell 51 421888 425984 := ⟨⟨1000374722838222085,1000744816974736482,999634899530438193,1000000000000000000⟩,by decide +kernel⟩
theorem cover51 : Cover 51 (8192*51) (8192*(51+1)) := (append (m:=421888) (single degree51_0) (single degree51_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
