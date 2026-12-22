import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree40_0 : Cell 40 327680 331776 := ⟨⟨1000000000000000000,1000604970765046036,998820212753226326,999414738776680634⟩,by decide +kernel⟩
theorem degree40_1 : Cell 40 331776 333824 := ⟨⟨1000604970765046036,1000903920382969002,999414738776680634,999708510282701348⟩,by decide +kernel⟩
theorem degree40_2 : Cell 40 333824 335872 := ⟨⟨1000903920382969002,1001200559127479540,999708510282701348,1000000000000000000⟩,by decide +kernel⟩
theorem cover40 : Cover 40 (8192*40) (8192*(40+1)) := (append (m:=333824) (append (m:=331776) (single degree40_0) (single degree40_1)) (single degree40_2))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
