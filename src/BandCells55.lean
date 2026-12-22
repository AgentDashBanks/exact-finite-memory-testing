import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree55_0 : Cell 55 450560 454656 := ⟨⟨1000000000000000000,1000322791774633710,999366130025900843,999684904278319129⟩,by decide +kernel⟩
theorem degree55_1 : Cell 55 454656 458752 := ⟨⟨1000322791774633710,1000641871179676150,999684904278319129,1000000000000000000⟩,by decide +kernel⟩
theorem cover55 : Cover 55 (8192*55) (8192*(55+1)) := (append (m:=454656) (single degree55_0) (single degree55_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
