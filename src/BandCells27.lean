import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree27_0 : Cell 27 221184 223232 := ⟨⟨1000000000000000000,1000657612274502014,997480749899616858,998121328989895305⟩,by decide +kernel⟩
theorem degree27_1 : Cell 27 223232 225280 := ⟨⟨1000657612274502014,1001307806300693359,998121328989895305,998754626606085209⟩,by decide +kernel⟩
theorem degree27_2 : Cell 27 225280 227328 := ⟨⟨1001307806300693359,1001950741041642034,998754626606085209,999380799616590321⟩,by decide +kernel⟩
theorem degree27_3 : Cell 27 227328 228352 := ⟨⟨1001950741041642034,1002269534501396913,999380799616590321,999691262073556139⟩,by decide +kernel⟩
theorem degree27_4 : Cell 27 228352 229376 := ⟨⟨1002269534501396913,1002586570526164686,999691262073556139,1000000000000000000⟩,by decide +kernel⟩
theorem cover27 : Cover 27 (8192*27) (8192*(27+1)) := (append (m:=227328) (append (m:=225280) (append (m:=223232) (single degree27_0) (single degree27_1)) (single degree27_2)) (append (m:=228352) (single degree27_3) (single degree27_4)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
