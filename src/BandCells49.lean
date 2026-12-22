import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree49_0 : Cell 49 401408 405504 := ⟨⟨1000000000000000000,1000405519543796120,999205473057846947,999605310743363990⟩,by decide +kernel⟩
theorem degree49_1 : Cell 49 405504 409600 := ⟨⟨1000405519543796120,1000805837434798768,999605310743363990,1000000000000000000⟩,by decide +kernel⟩
theorem cover49 : Cover 49 (8192*49) (8192*(49+1)) := (append (m:=405504) (single degree49_0) (single degree49_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
