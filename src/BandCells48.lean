import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree48_0 : Cell 48 393216 397312 := ⟨⟨1000000000000000000,1000422361674618917,999172831747051196,999589148946151390⟩,by decide +kernel⟩
theorem degree48_1 : Cell 48 397312 401408 := ⟨⟨1000422361674618917,1000839199505329907,999589148946151390,1000000000000000000⟩,by decide +kernel⟩
theorem cover48 : Cover 48 (8192*48) (8192*(48+1)) := (append (m:=397312) (single degree48_0) (single degree48_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
