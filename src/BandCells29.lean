import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree29_0 : Cell 29 237568 239616 := ⟨⟨1000000000000000000,1000571650849312890,997803534536759796,998361437954302847⟩,by decide +kernel⟩
theorem degree29_1 : Cell 29 239616 241664 := ⟨⟨1000571650849312890,1001137260693113242,998361437954302847,998913404145646804⟩,by decide +kernel⟩
theorem degree29_2 : Cell 29 241664 243712 := ⟨⟨1001137260693113242,1001696950683582999,998913404145646804,999459552770851281⟩,by decide +kernel⟩
theorem degree29_3 : Cell 29 243712 245760 := ⟨⟨1001696950683582999,1002250838453177599,999459552770851281,1000000000000000000⟩,by decide +kernel⟩
theorem cover29 : Cover 29 (8192*29) (8192*(29+1)) := (append (m:=241664) (append (m:=239616) (single degree29_0) (single degree29_1)) (append (m:=243712) (single degree29_2) (single degree29_3)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
