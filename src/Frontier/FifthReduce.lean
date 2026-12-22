import Frontier.FifthFour
namespace SharpT.Frontier.Nine.Fifth.Four
open Packed
set_option maxHeartbeats 200000000
theorem merge {p : Nat → Bool} (d i : Nat) (a : scan p d i=true) (b : scan p d (i+2^d)=true) : scan p (d+1) i=true := by rw [scan,a,b]; rfl
def entry (i : Nat) := if i < 10605 then stepOk cfg histories f g i else true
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
theorem part7_8192 : scan entry 7 8192 = true := by decide +kernel
theorem part7_8320 : scan entry 7 8320 = true := by decide +kernel
theorem part7_8448 : scan entry 7 8448 = true := by decide +kernel
theorem part7_8576 : scan entry 7 8576 = true := by decide +kernel
theorem part7_8704 : scan entry 7 8704 = true := by decide +kernel
theorem part7_8832 : scan entry 7 8832 = true := by decide +kernel
theorem part7_8960 : scan entry 7 8960 = true := by decide +kernel
theorem part7_9088 : scan entry 7 9088 = true := by decide +kernel
theorem part7_9216 : scan entry 7 9216 = true := by decide +kernel
theorem part7_9344 : scan entry 7 9344 = true := by decide +kernel
theorem part7_9472 : scan entry 7 9472 = true := by decide +kernel
theorem part7_9600 : scan entry 7 9600 = true := by decide +kernel
theorem part7_9728 : scan entry 7 9728 = true := by decide +kernel
theorem part7_9856 : scan entry 7 9856 = true := by decide +kernel
theorem part7_9984 : scan entry 7 9984 = true := by decide +kernel
theorem part7_10112 : scan entry 7 10112 = true := by decide +kernel
theorem part7_10240 : scan entry 7 10240 = true := by decide +kernel
theorem part7_10368 : scan entry 7 10368 = true := by decide +kernel
theorem part7_10496 : scan entry 7 10496 = true := by decide +kernel
theorem part7_10624 : scan entry 7 10624 = true := by decide +kernel
theorem part7_10752 : scan entry 7 10752 = true := by decide +kernel
theorem part7_10880 : scan entry 7 10880 = true := by decide +kernel
theorem part7_11008 : scan entry 7 11008 = true := by decide +kernel
theorem part7_11136 : scan entry 7 11136 = true := by decide +kernel
theorem part7_11264 : scan entry 7 11264 = true := by decide +kernel
theorem part7_11392 : scan entry 7 11392 = true := by decide +kernel
theorem part7_11520 : scan entry 7 11520 = true := by decide +kernel
theorem part7_11648 : scan entry 7 11648 = true := by decide +kernel
theorem part7_11776 : scan entry 7 11776 = true := by decide +kernel
theorem part7_11904 : scan entry 7 11904 = true := by decide +kernel
theorem part7_12032 : scan entry 7 12032 = true := by decide +kernel
theorem part7_12160 : scan entry 7 12160 = true := by decide +kernel
theorem part7_12288 : scan entry 7 12288 = true := by decide +kernel
theorem part7_12416 : scan entry 7 12416 = true := by decide +kernel
theorem part7_12544 : scan entry 7 12544 = true := by decide +kernel
theorem part7_12672 : scan entry 7 12672 = true := by decide +kernel
theorem part7_12800 : scan entry 7 12800 = true := by decide +kernel
theorem part7_12928 : scan entry 7 12928 = true := by decide +kernel
theorem part7_13056 : scan entry 7 13056 = true := by decide +kernel
theorem part7_13184 : scan entry 7 13184 = true := by decide +kernel
theorem part7_13312 : scan entry 7 13312 = true := by decide +kernel
theorem part7_13440 : scan entry 7 13440 = true := by decide +kernel
theorem part7_13568 : scan entry 7 13568 = true := by decide +kernel
theorem part7_13696 : scan entry 7 13696 = true := by decide +kernel
theorem part7_13824 : scan entry 7 13824 = true := by decide +kernel
theorem part7_13952 : scan entry 7 13952 = true := by decide +kernel
theorem part7_14080 : scan entry 7 14080 = true := by decide +kernel
theorem part7_14208 : scan entry 7 14208 = true := by decide +kernel
theorem part7_14336 : scan entry 7 14336 = true := by decide +kernel
theorem part7_14464 : scan entry 7 14464 = true := by decide +kernel
theorem part7_14592 : scan entry 7 14592 = true := by decide +kernel
theorem part7_14720 : scan entry 7 14720 = true := by decide +kernel
theorem part7_14848 : scan entry 7 14848 = true := by decide +kernel
theorem part7_14976 : scan entry 7 14976 = true := by decide +kernel
theorem part7_15104 : scan entry 7 15104 = true := by decide +kernel
theorem part7_15232 : scan entry 7 15232 = true := by decide +kernel
theorem part7_15360 : scan entry 7 15360 = true := by decide +kernel
theorem part7_15488 : scan entry 7 15488 = true := by decide +kernel
theorem part7_15616 : scan entry 7 15616 = true := by decide +kernel
theorem part7_15744 : scan entry 7 15744 = true := by decide +kernel
theorem part7_15872 : scan entry 7 15872 = true := by decide +kernel
theorem part7_16000 : scan entry 7 16000 = true := by decide +kernel
theorem part7_16128 : scan entry 7 16128 = true := by decide +kernel
theorem part7_16256 : scan entry 7 16256 = true := by decide +kernel
theorem part8_8192 : scan entry 8 8192 = true := merge (p:=entry) 7 8192 part7_8192 part7_8320
theorem part8_8448 : scan entry 8 8448 = true := merge (p:=entry) 7 8448 part7_8448 part7_8576
theorem part8_8704 : scan entry 8 8704 = true := merge (p:=entry) 7 8704 part7_8704 part7_8832
theorem part8_8960 : scan entry 8 8960 = true := merge (p:=entry) 7 8960 part7_8960 part7_9088
theorem part8_9216 : scan entry 8 9216 = true := merge (p:=entry) 7 9216 part7_9216 part7_9344
theorem part8_9472 : scan entry 8 9472 = true := merge (p:=entry) 7 9472 part7_9472 part7_9600
theorem part8_9728 : scan entry 8 9728 = true := merge (p:=entry) 7 9728 part7_9728 part7_9856
theorem part8_9984 : scan entry 8 9984 = true := merge (p:=entry) 7 9984 part7_9984 part7_10112
theorem part8_10240 : scan entry 8 10240 = true := merge (p:=entry) 7 10240 part7_10240 part7_10368
theorem part8_10496 : scan entry 8 10496 = true := merge (p:=entry) 7 10496 part7_10496 part7_10624
theorem part8_10752 : scan entry 8 10752 = true := merge (p:=entry) 7 10752 part7_10752 part7_10880
theorem part8_11008 : scan entry 8 11008 = true := merge (p:=entry) 7 11008 part7_11008 part7_11136
theorem part8_11264 : scan entry 8 11264 = true := merge (p:=entry) 7 11264 part7_11264 part7_11392
theorem part8_11520 : scan entry 8 11520 = true := merge (p:=entry) 7 11520 part7_11520 part7_11648
theorem part8_11776 : scan entry 8 11776 = true := merge (p:=entry) 7 11776 part7_11776 part7_11904
theorem part8_12032 : scan entry 8 12032 = true := merge (p:=entry) 7 12032 part7_12032 part7_12160
theorem part8_12288 : scan entry 8 12288 = true := merge (p:=entry) 7 12288 part7_12288 part7_12416
theorem part8_12544 : scan entry 8 12544 = true := merge (p:=entry) 7 12544 part7_12544 part7_12672
theorem part8_12800 : scan entry 8 12800 = true := merge (p:=entry) 7 12800 part7_12800 part7_12928
theorem part8_13056 : scan entry 8 13056 = true := merge (p:=entry) 7 13056 part7_13056 part7_13184
theorem part8_13312 : scan entry 8 13312 = true := merge (p:=entry) 7 13312 part7_13312 part7_13440
theorem part8_13568 : scan entry 8 13568 = true := merge (p:=entry) 7 13568 part7_13568 part7_13696
theorem part8_13824 : scan entry 8 13824 = true := merge (p:=entry) 7 13824 part7_13824 part7_13952
theorem part8_14080 : scan entry 8 14080 = true := merge (p:=entry) 7 14080 part7_14080 part7_14208
theorem part8_14336 : scan entry 8 14336 = true := merge (p:=entry) 7 14336 part7_14336 part7_14464
theorem part8_14592 : scan entry 8 14592 = true := merge (p:=entry) 7 14592 part7_14592 part7_14720
theorem part8_14848 : scan entry 8 14848 = true := merge (p:=entry) 7 14848 part7_14848 part7_14976
theorem part8_15104 : scan entry 8 15104 = true := merge (p:=entry) 7 15104 part7_15104 part7_15232
theorem part8_15360 : scan entry 8 15360 = true := merge (p:=entry) 7 15360 part7_15360 part7_15488
theorem part8_15616 : scan entry 8 15616 = true := merge (p:=entry) 7 15616 part7_15616 part7_15744
theorem part8_15872 : scan entry 8 15872 = true := merge (p:=entry) 7 15872 part7_15872 part7_16000
theorem part8_16128 : scan entry 8 16128 = true := merge (p:=entry) 7 16128 part7_16128 part7_16256
theorem part9_8192 : scan entry 9 8192 = true := merge (p:=entry) 8 8192 part8_8192 part8_8448
theorem part9_8704 : scan entry 9 8704 = true := merge (p:=entry) 8 8704 part8_8704 part8_8960
theorem part9_9216 : scan entry 9 9216 = true := merge (p:=entry) 8 9216 part8_9216 part8_9472
theorem part9_9728 : scan entry 9 9728 = true := merge (p:=entry) 8 9728 part8_9728 part8_9984
theorem part9_10240 : scan entry 9 10240 = true := merge (p:=entry) 8 10240 part8_10240 part8_10496
theorem part9_10752 : scan entry 9 10752 = true := merge (p:=entry) 8 10752 part8_10752 part8_11008
theorem part9_11264 : scan entry 9 11264 = true := merge (p:=entry) 8 11264 part8_11264 part8_11520
theorem part9_11776 : scan entry 9 11776 = true := merge (p:=entry) 8 11776 part8_11776 part8_12032
theorem part9_12288 : scan entry 9 12288 = true := merge (p:=entry) 8 12288 part8_12288 part8_12544
theorem part9_12800 : scan entry 9 12800 = true := merge (p:=entry) 8 12800 part8_12800 part8_13056
theorem part9_13312 : scan entry 9 13312 = true := merge (p:=entry) 8 13312 part8_13312 part8_13568
theorem part9_13824 : scan entry 9 13824 = true := merge (p:=entry) 8 13824 part8_13824 part8_14080
theorem part9_14336 : scan entry 9 14336 = true := merge (p:=entry) 8 14336 part8_14336 part8_14592
theorem part9_14848 : scan entry 9 14848 = true := merge (p:=entry) 8 14848 part8_14848 part8_15104
theorem part9_15360 : scan entry 9 15360 = true := merge (p:=entry) 8 15360 part8_15360 part8_15616
theorem part9_15872 : scan entry 9 15872 = true := merge (p:=entry) 8 15872 part8_15872 part8_16128
theorem part10_8192 : scan entry 10 8192 = true := merge (p:=entry) 9 8192 part9_8192 part9_8704
theorem part10_9216 : scan entry 10 9216 = true := merge (p:=entry) 9 9216 part9_9216 part9_9728
theorem part10_10240 : scan entry 10 10240 = true := merge (p:=entry) 9 10240 part9_10240 part9_10752
theorem part10_11264 : scan entry 10 11264 = true := merge (p:=entry) 9 11264 part9_11264 part9_11776
theorem part10_12288 : scan entry 10 12288 = true := merge (p:=entry) 9 12288 part9_12288 part9_12800
theorem part10_13312 : scan entry 10 13312 = true := merge (p:=entry) 9 13312 part9_13312 part9_13824
theorem part10_14336 : scan entry 10 14336 = true := merge (p:=entry) 9 14336 part9_14336 part9_14848
theorem part10_15360 : scan entry 10 15360 = true := merge (p:=entry) 9 15360 part9_15360 part9_15872
theorem part11_8192 : scan entry 11 8192 = true := merge (p:=entry) 10 8192 part10_8192 part10_9216
theorem part11_10240 : scan entry 11 10240 = true := merge (p:=entry) 10 10240 part10_10240 part10_11264
theorem part11_12288 : scan entry 11 12288 = true := merge (p:=entry) 10 12288 part10_12288 part10_13312
theorem part11_14336 : scan entry 11 14336 = true := merge (p:=entry) 10 14336 part10_14336 part10_15360
theorem part12_8192 : scan entry 12 8192 = true := merge (p:=entry) 11 8192 part11_8192 part11_10240
theorem part12_12288 : scan entry 12 12288 = true := merge (p:=entry) 11 12288 part11_12288 part11_14336
theorem part13_8192 : scan entry 13 8192 = true := merge (p:=entry) 12 8192 part12_8192 part12_12288
theorem bounds : run (stepOk cfg histories f g) = true := merge (p:=entry) 13 0 part13_0 part13_8192
#print axioms bounds
end SharpT.Frontier.Nine.Fifth.Four
