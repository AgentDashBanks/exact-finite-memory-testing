import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree33_0 : Cell 33 270336 272384 := ⟨⟨1000000000000000000,1000443527258173486,998287506033835154,998721703708726756⟩,by decide +kernel⟩
theorem degree33_1 : Cell 33 272384 274432 := ⟨⟨1000443527258173486,1000882893721109634,998721703708726756,999151803473249458⟩,by decide +kernel⟩
theorem degree33_2 : Cell 33 274432 276480 := ⟨⟨1000882893721109634,1001318173349056821,999151803473249458,999577878482194953⟩,by decide +kernel⟩
theorem degree33_3 : Cell 33 276480 278528 := ⟨⟨1001318173349056821,1001749438197577238,999577878482194953,1000000000000000000⟩,by decide +kernel⟩
theorem cover33 : Cover 33 (8192*33) (8192*(33+1)) := (append (m:=274432) (append (m:=272384) (single degree33_0) (single degree33_1)) (append (m:=276480) (single degree33_2) (single degree33_3)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
