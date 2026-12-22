import Frontier.BridgeThree
namespace SharpT.Frontier.Nine.Bridge.Three
open Packed
set_option maxHeartbeats 200000000
theorem merge {p : Nat → Bool} (d i : Nat) (a : scan p d i=true) (b : scan p d (i+2^d)=true) : scan p (d+1) i=true := by rw [scan,a,b]; rfl
def entry (i : Nat) := if i < 7780 then stepOk cfg histories f g i else true
theorem part7_0 : scan entry 7 0 = true := by decide +kernel
theorem part7_128 : scan entry 7 128 = true := by decide +kernel
theorem part7_256 : scan entry 7 256 = true := by decide +kernel
theorem part7_384 : scan entry 7 384 = true := by decide +kernel
theorem part7_512 : scan entry 7 512 = true := by decide +kernel
theorem part7_640 : scan entry 7 640 = true := by decide +kernel
theorem part7_768 : scan entry 7 768 = true := by decide +kernel
theorem part7_896 : scan entry 7 896 = true := by decide +kernel
theorem part7_1024 : scan entry 7 1024 = true := by decide +kernel
theorem part7_1152 : scan entry 7 1152 = true := by decide +kernel
theorem part7_1280 : scan entry 7 1280 = true := by decide +kernel
theorem part7_1408 : scan entry 7 1408 = true := by decide +kernel
theorem part7_1536 : scan entry 7 1536 = true := by decide +kernel
theorem part7_1664 : scan entry 7 1664 = true := by decide +kernel
theorem part7_1792 : scan entry 7 1792 = true := by decide +kernel
theorem part7_1920 : scan entry 7 1920 = true := by decide +kernel
theorem part7_2048 : scan entry 7 2048 = true := by decide +kernel
theorem part7_2176 : scan entry 7 2176 = true := by decide +kernel
theorem part7_2304 : scan entry 7 2304 = true := by decide +kernel
theorem part7_2432 : scan entry 7 2432 = true := by decide +kernel
theorem part7_2560 : scan entry 7 2560 = true := by decide +kernel
theorem part7_2688 : scan entry 7 2688 = true := by decide +kernel
theorem part7_2816 : scan entry 7 2816 = true := by decide +kernel
theorem part7_2944 : scan entry 7 2944 = true := by decide +kernel
theorem part7_3072 : scan entry 7 3072 = true := by decide +kernel
theorem part7_3200 : scan entry 7 3200 = true := by decide +kernel
theorem part7_3328 : scan entry 7 3328 = true := by decide +kernel
theorem part7_3456 : scan entry 7 3456 = true := by decide +kernel
theorem part7_3584 : scan entry 7 3584 = true := by decide +kernel
theorem part7_3712 : scan entry 7 3712 = true := by decide +kernel
theorem part7_3840 : scan entry 7 3840 = true := by decide +kernel
theorem part7_3968 : scan entry 7 3968 = true := by decide +kernel
theorem part7_4096 : scan entry 7 4096 = true := by decide +kernel
theorem part7_4224 : scan entry 7 4224 = true := by decide +kernel
theorem part7_4352 : scan entry 7 4352 = true := by decide +kernel
theorem part7_4480 : scan entry 7 4480 = true := by decide +kernel
theorem part7_4608 : scan entry 7 4608 = true := by decide +kernel
theorem part7_4736 : scan entry 7 4736 = true := by decide +kernel
theorem part7_4864 : scan entry 7 4864 = true := by decide +kernel
theorem part7_4992 : scan entry 7 4992 = true := by decide +kernel
theorem part7_5120 : scan entry 7 5120 = true := by decide +kernel
theorem part7_5248 : scan entry 7 5248 = true := by decide +kernel
theorem part7_5376 : scan entry 7 5376 = true := by decide +kernel
theorem part7_5504 : scan entry 7 5504 = true := by decide +kernel
theorem part7_5632 : scan entry 7 5632 = true := by decide +kernel
theorem part7_5760 : scan entry 7 5760 = true := by decide +kernel
theorem part7_5888 : scan entry 7 5888 = true := by decide +kernel
theorem part7_6016 : scan entry 7 6016 = true := by decide +kernel
theorem part7_6144 : scan entry 7 6144 = true := by decide +kernel
theorem part7_6272 : scan entry 7 6272 = true := by decide +kernel
theorem part7_6400 : scan entry 7 6400 = true := by decide +kernel
theorem part7_6528 : scan entry 7 6528 = true := by decide +kernel
theorem part7_6656 : scan entry 7 6656 = true := by decide +kernel
theorem part7_6784 : scan entry 7 6784 = true := by decide +kernel
theorem part7_6912 : scan entry 7 6912 = true := by decide +kernel
theorem part7_7040 : scan entry 7 7040 = true := by decide +kernel
theorem part7_7168 : scan entry 7 7168 = true := by decide +kernel
theorem part7_7296 : scan entry 7 7296 = true := by decide +kernel
theorem part7_7424 : scan entry 7 7424 = true := by decide +kernel
theorem part7_7552 : scan entry 7 7552 = true := by decide +kernel
theorem part7_7680 : scan entry 7 7680 = true := by decide +kernel
theorem part7_7808 : scan entry 7 7808 = true := by decide +kernel
theorem part7_7936 : scan entry 7 7936 = true := by decide +kernel
theorem part7_8064 : scan entry 7 8064 = true := by decide +kernel
theorem part8_0 : scan entry 8 0 = true := merge (p:=entry) 7 0 part7_0 part7_128
theorem part8_256 : scan entry 8 256 = true := merge (p:=entry) 7 256 part7_256 part7_384
theorem part8_512 : scan entry 8 512 = true := merge (p:=entry) 7 512 part7_512 part7_640
theorem part8_768 : scan entry 8 768 = true := merge (p:=entry) 7 768 part7_768 part7_896
theorem part8_1024 : scan entry 8 1024 = true := merge (p:=entry) 7 1024 part7_1024 part7_1152
theorem part8_1280 : scan entry 8 1280 = true := merge (p:=entry) 7 1280 part7_1280 part7_1408
theorem part8_1536 : scan entry 8 1536 = true := merge (p:=entry) 7 1536 part7_1536 part7_1664
theorem part8_1792 : scan entry 8 1792 = true := merge (p:=entry) 7 1792 part7_1792 part7_1920
theorem part8_2048 : scan entry 8 2048 = true := merge (p:=entry) 7 2048 part7_2048 part7_2176
theorem part8_2304 : scan entry 8 2304 = true := merge (p:=entry) 7 2304 part7_2304 part7_2432
theorem part8_2560 : scan entry 8 2560 = true := merge (p:=entry) 7 2560 part7_2560 part7_2688
theorem part8_2816 : scan entry 8 2816 = true := merge (p:=entry) 7 2816 part7_2816 part7_2944
theorem part8_3072 : scan entry 8 3072 = true := merge (p:=entry) 7 3072 part7_3072 part7_3200
theorem part8_3328 : scan entry 8 3328 = true := merge (p:=entry) 7 3328 part7_3328 part7_3456
theorem part8_3584 : scan entry 8 3584 = true := merge (p:=entry) 7 3584 part7_3584 part7_3712
theorem part8_3840 : scan entry 8 3840 = true := merge (p:=entry) 7 3840 part7_3840 part7_3968
theorem part8_4096 : scan entry 8 4096 = true := merge (p:=entry) 7 4096 part7_4096 part7_4224
theorem part8_4352 : scan entry 8 4352 = true := merge (p:=entry) 7 4352 part7_4352 part7_4480
theorem part8_4608 : scan entry 8 4608 = true := merge (p:=entry) 7 4608 part7_4608 part7_4736
theorem part8_4864 : scan entry 8 4864 = true := merge (p:=entry) 7 4864 part7_4864 part7_4992
theorem part8_5120 : scan entry 8 5120 = true := merge (p:=entry) 7 5120 part7_5120 part7_5248
theorem part8_5376 : scan entry 8 5376 = true := merge (p:=entry) 7 5376 part7_5376 part7_5504
theorem part8_5632 : scan entry 8 5632 = true := merge (p:=entry) 7 5632 part7_5632 part7_5760
theorem part8_5888 : scan entry 8 5888 = true := merge (p:=entry) 7 5888 part7_5888 part7_6016
theorem part8_6144 : scan entry 8 6144 = true := merge (p:=entry) 7 6144 part7_6144 part7_6272
theorem part8_6400 : scan entry 8 6400 = true := merge (p:=entry) 7 6400 part7_6400 part7_6528
theorem part8_6656 : scan entry 8 6656 = true := merge (p:=entry) 7 6656 part7_6656 part7_6784
theorem part8_6912 : scan entry 8 6912 = true := merge (p:=entry) 7 6912 part7_6912 part7_7040
theorem part8_7168 : scan entry 8 7168 = true := merge (p:=entry) 7 7168 part7_7168 part7_7296
theorem part8_7424 : scan entry 8 7424 = true := merge (p:=entry) 7 7424 part7_7424 part7_7552
theorem part8_7680 : scan entry 8 7680 = true := merge (p:=entry) 7 7680 part7_7680 part7_7808
theorem part8_7936 : scan entry 8 7936 = true := merge (p:=entry) 7 7936 part7_7936 part7_8064
theorem part9_0 : scan entry 9 0 = true := merge (p:=entry) 8 0 part8_0 part8_256
theorem part9_512 : scan entry 9 512 = true := merge (p:=entry) 8 512 part8_512 part8_768
theorem part9_1024 : scan entry 9 1024 = true := merge (p:=entry) 8 1024 part8_1024 part8_1280
theorem part9_1536 : scan entry 9 1536 = true := merge (p:=entry) 8 1536 part8_1536 part8_1792
theorem part9_2048 : scan entry 9 2048 = true := merge (p:=entry) 8 2048 part8_2048 part8_2304
theorem part9_2560 : scan entry 9 2560 = true := merge (p:=entry) 8 2560 part8_2560 part8_2816
theorem part9_3072 : scan entry 9 3072 = true := merge (p:=entry) 8 3072 part8_3072 part8_3328
theorem part9_3584 : scan entry 9 3584 = true := merge (p:=entry) 8 3584 part8_3584 part8_3840
theorem part9_4096 : scan entry 9 4096 = true := merge (p:=entry) 8 4096 part8_4096 part8_4352
theorem part9_4608 : scan entry 9 4608 = true := merge (p:=entry) 8 4608 part8_4608 part8_4864
theorem part9_5120 : scan entry 9 5120 = true := merge (p:=entry) 8 5120 part8_5120 part8_5376
theorem part9_5632 : scan entry 9 5632 = true := merge (p:=entry) 8 5632 part8_5632 part8_5888
theorem part9_6144 : scan entry 9 6144 = true := merge (p:=entry) 8 6144 part8_6144 part8_6400
theorem part9_6656 : scan entry 9 6656 = true := merge (p:=entry) 8 6656 part8_6656 part8_6912
theorem part9_7168 : scan entry 9 7168 = true := merge (p:=entry) 8 7168 part8_7168 part8_7424
theorem part9_7680 : scan entry 9 7680 = true := merge (p:=entry) 8 7680 part8_7680 part8_7936
theorem part10_0 : scan entry 10 0 = true := merge (p:=entry) 9 0 part9_0 part9_512
theorem part10_1024 : scan entry 10 1024 = true := merge (p:=entry) 9 1024 part9_1024 part9_1536
theorem part10_2048 : scan entry 10 2048 = true := merge (p:=entry) 9 2048 part9_2048 part9_2560
theorem part10_3072 : scan entry 10 3072 = true := merge (p:=entry) 9 3072 part9_3072 part9_3584
theorem part10_4096 : scan entry 10 4096 = true := merge (p:=entry) 9 4096 part9_4096 part9_4608
theorem part10_5120 : scan entry 10 5120 = true := merge (p:=entry) 9 5120 part9_5120 part9_5632
theorem part10_6144 : scan entry 10 6144 = true := merge (p:=entry) 9 6144 part9_6144 part9_6656
theorem part10_7168 : scan entry 10 7168 = true := merge (p:=entry) 9 7168 part9_7168 part9_7680
theorem part11_0 : scan entry 11 0 = true := merge (p:=entry) 10 0 part10_0 part10_1024
theorem part11_2048 : scan entry 11 2048 = true := merge (p:=entry) 10 2048 part10_2048 part10_3072
theorem part11_4096 : scan entry 11 4096 = true := merge (p:=entry) 10 4096 part10_4096 part10_5120
theorem part11_6144 : scan entry 11 6144 = true := merge (p:=entry) 10 6144 part10_6144 part10_7168
theorem part12_0 : scan entry 12 0 = true := merge (p:=entry) 11 0 part11_0 part11_2048
theorem part12_4096 : scan entry 12 4096 = true := merge (p:=entry) 11 4096 part11_4096 part11_6144
theorem part13_0 : scan entry 13 0 = true := merge (p:=entry) 12 0 part12_0 part12_4096
theorem bounds : run (stepOk cfg histories f g) = true := part13_0
#print axioms bounds
end SharpT.Frontier.Nine.Bridge.Three
