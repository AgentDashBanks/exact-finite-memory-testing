import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree35_0 : Cell 35 286720 288768 := ⟨⟨1000000000000000000,1000395050878703788,998471595446678213,998858826924546642⟩,by decide +kernel⟩
theorem degree35_1 : Cell 35 288768 290816 := ⟨⟨1000395050878703788,1000786592804986442,998858826924546642,999242599473185842⟩,by decide +kernel⟩
theorem degree35_2 : Cell 35 290816 292864 := ⟨⟨1000786592804986442,1001174684797673388,999242599473185842,999622971503895080⟩,by decide +kernel⟩
theorem degree35_3 : Cell 35 292864 294912 := ⟨⟨1001174684797673388,1001559384437359847,999622971503895080,1000000000000000000⟩,by decide +kernel⟩
theorem cover35 : Cover 35 (8192*35) (8192*(35+1)) := (append (m:=290816) (append (m:=288768) (single degree35_0) (single degree35_1)) (append (m:=292864) (single degree35_2) (single degree35_3)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
