import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree50_0 : Cell 50 409600 413696 := ⟨⟨1000000000000000000,1000389665187219304,999236219822960204,999620537343443310⟩,by decide +kernel⟩
theorem degree50_1 : Cell 50 413696 417792 := ⟨⟨1000389665187219304,1000774426335921089,999620537343443310,1000000000000000000⟩,by decide +kernel⟩
theorem cover50 : Cover 50 (8192*50) (8192*(50+1)) := (append (m:=413696) (single degree50_0) (single degree50_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
