import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree36_0 : Cell 36 294912 299008 := ⟨⟨1000000000000000000,1000744247452013332,998552704118976538,999282625508234283⟩,by decide +kernel⟩
theorem degree36_1 : Cell 36 299008 301056 := ⟨⟨1000744247452013332,1001111573633900440,999282625508234283,999642855367507264⟩,by decide +kernel⟩
theorem degree36_2 : Cell 36 301056 303104 := ⟨⟨1001111573633900440,1001475770815308233,999642855367507264,1000000000000000000⟩,by decide +kernel⟩
theorem cover36 : Cover 36 (8192*36) (8192*(36+1)) := (append (m:=301056) (append (m:=299008) (single degree36_0) (single degree36_1)) (single degree36_2))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
