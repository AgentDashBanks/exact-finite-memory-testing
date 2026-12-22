import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree46_0 : Cell 46 376832 380928 := ⟨⟨1000000000000000000,1000459353548654925,999101212891057177,999553698695490386⟩,by decide +kernel⟩
theorem degree46_1 : Cell 46 380928 385024 := ⟨⟨1000459353548654925,1000912454445509099,999553698695490386,1000000000000000000⟩,by decide +kernel⟩
theorem cover46 : Cover 46 (8192*46) (8192*(46+1)) := (append (m:=380928) (single degree46_0) (single degree46_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
