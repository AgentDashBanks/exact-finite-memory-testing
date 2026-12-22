import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree30_0 : Cell 30 245760 247808 := ⟨⟨1000000000000000000,1000534858645237657,997942148006683742,998464588530366368⟩,by decide +kernel⟩
theorem degree30_1 : Cell 30 247808 249856 := ⟨⟨1000534858645237657,1001064238286703780,998464588530366368,998981641066876669⟩,by decide +kernel⟩
theorem degree30_2 : Cell 30 249856 251904 := ⟨⟨1001064238286703780,1001588245392695390,998981641066876669,999493410814760355⟩,by decide +kernel⟩
theorem degree30_3 : Cell 30 251904 253952 := ⟨⟨1001588245392695390,1002106983434369613,999493410814760355,1000000000000000000⟩,by decide +kernel⟩
theorem cover30 : Cover 30 (8192*30) (8192*(30+1)) := (append (m:=249856) (append (m:=247808) (single degree30_0) (single degree30_1)) (append (m:=251904) (single degree30_2) (single degree30_3)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
