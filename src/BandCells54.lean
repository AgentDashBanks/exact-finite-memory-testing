import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree54_0 : Cell 54 442368 446464 := ⟨⟨1000000000000000000,1000334712455467222,999342945575447346,999673413092816827⟩,by decide +kernel⟩
theorem degree54_1 : Cell 54 446464 450560 := ⟨⟨1000334712455467222,1000665507935136241,999673413092816827,1000000000000000000⟩,by decide +kernel⟩
theorem cover54 : Cover 54 (8192*54) (8192*(54+1)) := (append (m:=446464) (single degree54_0) (single degree54_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
