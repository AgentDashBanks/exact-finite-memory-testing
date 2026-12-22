import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree59_0 : Cell 59 483328 487424 := ⟨⟨1000000000000000000,1000280953670657691,999447598446531553,999725297776691299⟩,by decide +kernel⟩
theorem degree59_1 : Cell 59 487424 491520 := ⟨⟨1000280953670657691,1000558884550952666,999725297776691299,1000000000000000000⟩,by decide +kernel⟩
theorem cover59 : Cover 59 (8192*59) (8192*(59+1)) := (append (m:=487424) (single degree59_0) (single degree59_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
