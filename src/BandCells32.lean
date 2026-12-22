import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree32_0 : Cell 32 262144 264192 := ⟨⟨1000000000000000000,1000471182584486309,998182733343251344,998643683865649651⟩,by decide +kernel⟩
theorem degree32_1 : Cell 32 264192 266240 := ⟨⟨1000471182584486309,1000937817245932245,998643683865649651,999100157331973772⟩,by decide +kernel⟩
theorem degree32_2 : Cell 32 266240 268288 := ⟨⟨1000937817245932245,1001399987190499852,999100157331973772,999552236015210820⟩,by decide +kernel⟩
theorem degree32_3 : Cell 32 268288 270336 := ⟨⟨1001399987190499852,1001857773418939989,999552236015210820,1000000000000000000⟩,by decide +kernel⟩
theorem cover32 : Cover 32 (8192*32) (8192*(32+1)) := (append (m:=266240) (append (m:=264192) (single degree32_0) (single degree32_1)) (append (m:=268288) (single degree32_2) (single degree32_3)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
