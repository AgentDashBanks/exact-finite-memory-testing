import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree43_0 : Cell 43 352256 356352 := ⟨⟨1000000000000000000,1000524666563527399,998975000772995373,999491259520440516⟩,by decide +kernel⟩
theorem degree43_1 : Cell 43 356352 360448 := ⟨⟨1000524666563527399,1001041726160705407,999491259520440516,1000000000000000000⟩,by decide +kernel⟩
theorem cover43 : Cover 43 (8192*43) (8192*(43+1)) := (append (m:=356352) (single degree43_0) (single degree43_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
