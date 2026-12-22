import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree41_0 : Cell 41 335872 339968 := ⟨⟨1000000000000000000,1000576267318611768,998875491155270155,999442059375614716⟩,by decide +kernel⟩
theorem degree41_1 : Cell 41 339968 342016 := ⟨⟨1000576267318611768,1000861109784616699,999442059375614716,999722092486976201⟩,by decide +kernel⟩
theorem degree41_2 : Cell 41 342016 344064 := ⟨⟨1000861109784616699,1001143800229958382,999722092486976201,1000000000000000000⟩,by decide +kernel⟩
theorem cover41 : Cover 41 (8192*41) (8192*(41+1)) := (append (m:=342016) (append (m:=339968) (single degree41_0) (single degree41_1)) (single degree41_2))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
