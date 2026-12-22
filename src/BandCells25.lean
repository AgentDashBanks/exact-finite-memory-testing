import BandSeed
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000
theorem degree25_0 : Cell 25 204800 206848 := ⟨⟨1000000000000000000,1000764534044987221,997081230452824504,997824310833861960⟩,by decide +kernel⟩
theorem degree25_1 : Cell 25 206848 208896 := ⟨⟨1000764534044987221,1001519820140888177,997824310833861960,998558327237653400⟩,by decide +kernel⟩
theorem degree25_2 : Cell 25 208896 210944 := ⟨⟨1001519820140888177,1002266071028006356,998558327237653400,999283489390890989⟩,by decide +kernel⟩
theorem degree25_3 : Cell 25 210944 211968 := ⟨⟨1002266071028006356,1002635872802848128,999283489390890989,999642813735097902⟩,by decide +kernel⟩
theorem degree25_4 : Cell 25 211968 212992 := ⟨⟨1002635872802848128,1003003492358086755,999642813735097902,1000000000000000000⟩,by decide +kernel⟩
theorem cover25 : Cover 25 (8192*25) (8192*(25+1)) := (append (m:=210944) (append (m:=208896) (append (m:=206848) (single degree25_0) (single degree25_1)) (single degree25_2)) (append (m:=211968) (single degree25_3) (single degree25_4)))
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
