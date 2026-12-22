import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree47_0 : Cell 47 385024 389120 := ⟨⟨1000000000000000000,1000440275381964378,999138136994502833,999571973771458047⟩,by decide +kernel⟩
theorem degree47_1 : Cell 47 389120 393216 := ⟨⟨1000440275381964378,1000874677561926950,999571973771458047,1000000000000000000⟩,by decide +kernel⟩
theorem cover47 : Cover 47 (8192*47) (8192*(47+1)) := (append (m:=389120) (single degree47_0) (single degree47_1))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
