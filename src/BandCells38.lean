import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree38_0 : Cell 38 311296 315392 := ⟨⟨1000000000000000000,1000669207073275786,998696689869730173,999353715175721777⟩,by decide +kernel⟩
theorem degree38_1 : Cell 38 315392 317440 := ⟨⟨1000669207073275786,1000999707935577239,999353715175721777,999678179206456502⟩,by decide +kernel⟩
theorem degree38_2 : Cell 38 317440 319488 := ⟨⟨1000999707935577239,1001327530065070805,999678179206456502,1000000000000000000⟩,by decide +kernel⟩
theorem cover38 : Cover 38 (8192*38) (8192*(38+1)) := (append (m:=317440) (append (m:=315392) (single degree38_0) (single degree38_1)) (single degree38_2))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
