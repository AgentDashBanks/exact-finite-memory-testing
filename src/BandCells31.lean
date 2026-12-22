import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree31_0 : Cell 31 253952 256000 := ⟨⟨1000000000000000000,1000501507984989623,998068044579064945,998558297875806856⟩,by decide +kernel⟩
theorem degree31_1 : Cell 31 256000 258048 := ⟨⟨1000501507984989623,1000998031372627440,998558297875806856,999043646731025418⟩,by decide +kernel⟩
theorem degree31_2 : Cell 31 258048 260096 := ⟨⟨1000998031372627440,1001489664105784051,999043646731025418,999524184001627577⟩,by decide +kernel⟩
theorem degree31_3 : Cell 31 260096 262144 := ⟨⟨1001489664105784051,1001976497562387851,999524184001627577,1000000000000000000⟩,by decide +kernel⟩
theorem cover31 : Cover 31 (8192*31) (8192*(31+1)) := (append (m:=258048) (append (m:=256000) (single degree31_0) (single degree31_1)) (append (m:=260096) (single degree31_2) (single degree31_3)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
