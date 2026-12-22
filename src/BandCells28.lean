import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree28_0 : Cell 28 229376 231424 := ⟨⟨1000000000000000000,1000612375042734990,997650432322905527,998247534129570346⟩,by decide +kernel⟩
theorem degree28_1 : Cell 28 231424 233472 := ⟨⟨1000612375042734990,1001218067526937403,998247534129570346,998838072235385583⟩,by decide +kernel⟩
theorem degree28_2 : Cell 28 233472 235520 := ⟨⟨1001218067526937403,1001817215909171039,998838072235385583,999422183334059452⟩,by decide +kernel⟩
theorem degree28_3 : Cell 28 235520 236544 := ⟨⟨1001817215909171039,1002114378188965583,999422183334059452,999711870341675143⟩,by decide +kernel⟩
theorem degree28_4 : Cell 28 236544 237568 := ⟨⟨1002114378188965583,1002409954490460580,999711870341675143,1000000000000000000⟩,by decide +kernel⟩
theorem cover28 : Cover 28 (8192*28) (8192*(28+1)) := (append (m:=235520) (append (m:=233472) (append (m:=231424) (single degree28_0) (single degree28_1)) (single degree28_2)) (append (m:=236544) (single degree28_3) (single degree28_4)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
