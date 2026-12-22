import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree34_0 : Cell 34 278528 280576 := ⟨⟨1000000000000000000,1000418237464149717,998383473538266162,998793180879076183⟩,by decide +kernel⟩
theorem degree34_1 : Cell 34 280576 282624 := ⟨⟨1000418237464149717,1000832658545980823,998793180879076183,999199127832676208⟩,by decide +kernel⟩
theorem degree34_2 : Cell 34 282624 284672 := ⟨⟨1000832658545980823,1001243329209010344,999199127832676208,999601379664442444⟩,by decide +kernel⟩
theorem degree34_3 : Cell 34 284672 286720 := ⟨⟨1001243329209010344,1001650313764908361,999601379664442444,1000000000000000000⟩,by decide +kernel⟩
theorem cover34 : Cover 34 (8192*34) (8192*(34+1)) := (append (m:=282624) (append (m:=280576) (single degree34_0) (single degree34_1)) (append (m:=284672) (single degree34_2) (single degree34_3)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
