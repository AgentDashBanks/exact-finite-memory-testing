import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree26_0 : Cell 26 212992 215040 := ⟨⟨1000000000000000000,1000708055055722913,997292004432248395,997980985572303530⟩,by decide +kernel⟩
theorem degree26_1 : Cell 26 215040 217088 := ⟨⟨1000708055055722913,1001407844121574148,997980985572303530,998661858916666585⟩,by decide +kernel⟩
theorem degree26_2 : Cell 26 217088 219136 := ⟨⟨1001407844121574148,1002099550607169068,998661858916666585,999334805370729745⟩,by decide +kernel⟩
theorem degree26_3 : Cell 26 219136 220160 := ⟨⟨1002099550607169068,1002442428579216987,999334805370729745,999668360943220170⟩,by decide +kernel⟩
theorem degree26_4 : Cell 26 220160 221184 := ⟨⟨1002442428579216987,1002783352027359443,999668360943220170,1000000000000000000⟩,by decide +kernel⟩
theorem cover26 : Cover 26 (8192*26) (8192*(26+1)) := (append (m:=219136) (append (m:=217088) (append (m:=215040) (single degree26_0) (single degree26_1)) (single degree26_2)) (append (m:=220160) (single degree26_3) (single degree26_4)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
