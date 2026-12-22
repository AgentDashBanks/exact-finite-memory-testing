import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree39_0 : Cell 39 319488 323584 := ⟨⟨1000000000000000000,1000635873795507046,998760756277869772,999385361299504709⟩,by decide +kernel⟩
theorem degree39_1 : Cell 39 323584 325632 := ⟨⟨1000635873795507046,1000950005513696223,999385361299504709,999693907480826640⟩,by decide +kernel⟩
theorem degree39_2 : Cell 39 325632 327680 := ⟨⟨1000950005513696223,1001261651478840931,999693907480826640,1000000000000000000⟩,by decide +kernel⟩
theorem cover39 : Cover 39 (8192*39) (8192*(39+1)) := (append (m:=325632) (append (m:=323584) (single degree39_0) (single degree39_1)) (single degree39_2))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
