import FeeData10
import FeeData20
import FeeData30
import FeeData40
import FeeData50
import FeeData59
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
def Wide (k : Nat) := ∃ a b, 0 < a ∧ a*(k+1)*(k+2) ≤ 2*D ∧
  2*D ≤ b*k*(k+1) ∧ Hit k (4*k) (4*k+4) a b
def Band (a b : Nat) := ∀ k, a ≤ k → k ≤ b → Wide k
theorem one {k : Nat} (e : Wide k) : Band k k := by
  intro i l u
  rwa [Nat.le_antisymm u l]
theorem combine {a b c : Nat} (p : Band a b) (q : Band (b+1) c) : Band a c := by
  intro k l u
  by_cases h : k ≤ b
  · exact p k l h
  exact q k (by omega) u
theorem wide7 : Wide 7 := ⟨27777777777,35714285715,by decide +kernel,by decide +kernel,by decide +kernel,fee7x28⟩
theorem wide8 : Wide 8 := ⟨22222222222,27777777778,by decide +kernel,by decide +kernel,by decide +kernel,fee8x32⟩
theorem wide9 : Wide 9 := ⟨18181818181,22222222223,by decide +kernel,by decide +kernel,by decide +kernel,fee9x36⟩
theorem wide10 : Wide 10 := ⟨15151515151,18181818182,by decide +kernel,by decide +kernel,by decide +kernel,fee10x40⟩
theorem wide11 : Wide 11 := ⟨12820512820,15151515152,by decide +kernel,by decide +kernel,by decide +kernel,fee11x44⟩
theorem wide12 : Wide 12 := ⟨10989010989,12820512821,by decide +kernel,by decide +kernel,by decide +kernel,fee12x48⟩
theorem wide13 : Wide 13 := ⟨9523809523,10989010990,by decide +kernel,by decide +kernel,by decide +kernel,fee13x52⟩
theorem wide14 : Wide 14 := ⟨8333333333,9523809524,by decide +kernel,by decide +kernel,by decide +kernel,fee14x56⟩
theorem wide15 : Wide 15 := ⟨7352941176,8333333334,by decide +kernel,by decide +kernel,by decide +kernel,fee15x60⟩
theorem wide16 : Wide 16 := ⟨6535947712,7352941177,by decide +kernel,by decide +kernel,by decide +kernel,fee16x64⟩
theorem wide17 : Wide 17 := ⟨5847953216,6535947713,by decide +kernel,by decide +kernel,by decide +kernel,fee17x68⟩
theorem wide18 : Wide 18 := ⟨5263157894,5847953217,by decide +kernel,by decide +kernel,by decide +kernel,fee18x72⟩
theorem wide19 : Wide 19 := ⟨4761904761,5263157895,by decide +kernel,by decide +kernel,by decide +kernel,fee19x76⟩
theorem wide20 : Wide 20 := ⟨4329004329,4761904762,by decide +kernel,by decide +kernel,by decide +kernel,fee20x80⟩
theorem wide21 : Wide 21 := ⟨3952569169,4329004330,by decide +kernel,by decide +kernel,by decide +kernel,fee21x84⟩
theorem wide22 : Wide 22 := ⟨3623188405,3952569170,by decide +kernel,by decide +kernel,by decide +kernel,fee22x88⟩
theorem wide23 : Wide 23 := ⟨3333333333,3623188406,by decide +kernel,by decide +kernel,by decide +kernel,fee23x92⟩
theorem wide24 : Wide 24 := ⟨3076923076,3333333334,by decide +kernel,by decide +kernel,by decide +kernel,fee24x96⟩
theorem wide25 : Wide 25 := ⟨2849002849,3076923077,by decide +kernel,by decide +kernel,by decide +kernel,fee25x100⟩
theorem wide26 : Wide 26 := ⟨2645502645,2849002850,by decide +kernel,by decide +kernel,by decide +kernel,fee26x104⟩
theorem wide27 : Wide 27 := ⟨2463054187,2645502646,by decide +kernel,by decide +kernel,by decide +kernel,fee27x108⟩
theorem wide28 : Wide 28 := ⟨2298850574,2463054188,by decide +kernel,by decide +kernel,by decide +kernel,fee28x112⟩
theorem wide29 : Wide 29 := ⟨2150537634,2298850575,by decide +kernel,by decide +kernel,by decide +kernel,fee29x116⟩
theorem wide30 : Wide 30 := ⟨2016129032,2150537635,by decide +kernel,by decide +kernel,by decide +kernel,fee30x120⟩
theorem wide31 : Wide 31 := ⟨1893939393,2016129033,by decide +kernel,by decide +kernel,by decide +kernel,fee31x124⟩
theorem wide32 : Wide 32 := ⟨1782531194,1893939394,by decide +kernel,by decide +kernel,by decide +kernel,fee32x128⟩
theorem wide33 : Wide 33 := ⟨1680672268,1782531195,by decide +kernel,by decide +kernel,by decide +kernel,fee33x132⟩
theorem wide34 : Wide 34 := ⟨1587301587,1680672269,by decide +kernel,by decide +kernel,by decide +kernel,fee34x136⟩
theorem wide35 : Wide 35 := ⟨1501501501,1587301588,by decide +kernel,by decide +kernel,by decide +kernel,fee35x140⟩
theorem wide36 : Wide 36 := ⟨1422475106,1501501502,by decide +kernel,by decide +kernel,by decide +kernel,fee36x144⟩
theorem wide37 : Wide 37 := ⟨1349527665,1422475107,by decide +kernel,by decide +kernel,by decide +kernel,fee37x148⟩
theorem wide38 : Wide 38 := ⟨1282051282,1349527666,by decide +kernel,by decide +kernel,by decide +kernel,fee38x152⟩
theorem wide39 : Wide 39 := ⟨1219512195,1282051283,by decide +kernel,by decide +kernel,by decide +kernel,fee39x156⟩
theorem wide40 : Wide 40 := ⟨1161440185,1219512196,by decide +kernel,by decide +kernel,by decide +kernel,fee40x160⟩
theorem wide41 : Wide 41 := ⟨1107419712,1161440186,by decide +kernel,by decide +kernel,by decide +kernel,fee41x164⟩
theorem wide42 : Wide 42 := ⟨1057082452,1107419713,by decide +kernel,by decide +kernel,by decide +kernel,fee42x168⟩
theorem wide43 : Wide 43 := ⟨1010101010,1057082453,by decide +kernel,by decide +kernel,by decide +kernel,fee43x172⟩
theorem wide44 : Wide 44 := ⟨966183574,1010101011,by decide +kernel,by decide +kernel,by decide +kernel,fee44x176⟩
theorem wide45 : Wide 45 := ⟨925069380,966183575,by decide +kernel,by decide +kernel,by decide +kernel,fee45x180⟩
theorem wide46 : Wide 46 := ⟨886524822,925069381,by decide +kernel,by decide +kernel,by decide +kernel,fee46x184⟩
theorem wide47 : Wide 47 := ⟨850340136,886524823,by decide +kernel,by decide +kernel,by decide +kernel,fee47x188⟩
theorem wide48 : Wide 48 := ⟨816326530,850340137,by decide +kernel,by decide +kernel,by decide +kernel,fee48x192⟩
theorem wide49 : Wide 49 := ⟨784313725,816326531,by decide +kernel,by decide +kernel,by decide +kernel,fee49x196⟩
theorem wide50 : Wide 50 := ⟨754147812,784313726,by decide +kernel,by decide +kernel,by decide +kernel,fee50x200⟩
theorem wide51 : Wide 51 := ⟨725689404,754147813,by decide +kernel,by decide +kernel,by decide +kernel,fee51x204⟩
theorem wide52 : Wide 52 := ⟨698812019,725689405,by decide +kernel,by decide +kernel,by decide +kernel,fee52x208⟩
theorem wide53 : Wide 53 := ⟨673400673,698812020,by decide +kernel,by decide +kernel,by decide +kernel,fee53x212⟩
theorem wide54 : Wide 54 := ⟨649350649,673400674,by decide +kernel,by decide +kernel,by decide +kernel,fee54x216⟩
theorem wide55 : Wide 55 := ⟨626566416,649350650,by decide +kernel,by decide +kernel,by decide +kernel,fee55x220⟩
theorem wide56 : Wide 56 := ⟨604960677,626566417,by decide +kernel,by decide +kernel,by decide +kernel,fee56x224⟩
theorem wide57 : Wide 57 := ⟨584453535,604960678,by decide +kernel,by decide +kernel,by decide +kernel,fee57x228⟩
theorem wide58 : Wide 58 := ⟨564971751,584453536,by decide +kernel,by decide +kernel,by decide +kernel,fee58x232⟩
theorem wide59 : Wide 59 := ⟨546448087,564971752,by decide +kernel,by decide +kernel,by decide +kernel,fee59x236⟩
theorem all_wide : Band 7 59 := (combine (b:=33) (combine (b:=20) (combine (b:=13) (combine (b:=10) (combine (b:=8) (combine (b:=7) (one wide7) (one wide8)) (combine (b:=9) (one wide9) (one wide10))) (combine (b:=12) (combine (b:=11) (one wide11) (one wide12)) (one wide13))) (combine (b:=17) (combine (b:=15) (combine (b:=14) (one wide14) (one wide15)) (combine (b:=16) (one wide16) (one wide17))) (combine (b:=19) (combine (b:=18) (one wide18) (one wide19)) (one wide20)))) (combine (b:=27) (combine (b:=24) (combine (b:=22) (combine (b:=21) (one wide21) (one wide22)) (combine (b:=23) (one wide23) (one wide24))) (combine (b:=26) (combine (b:=25) (one wide25) (one wide26)) (one wide27))) (combine (b:=30) (combine (b:=29) (combine (b:=28) (one wide28) (one wide29)) (one wide30)) (combine (b:=32) (combine (b:=31) (one wide31) (one wide32)) (one wide33))))) (combine (b:=46) (combine (b:=40) (combine (b:=37) (combine (b:=35) (combine (b:=34) (one wide34) (one wide35)) (combine (b:=36) (one wide36) (one wide37))) (combine (b:=39) (combine (b:=38) (one wide38) (one wide39)) (one wide40))) (combine (b:=43) (combine (b:=42) (combine (b:=41) (one wide41) (one wide42)) (one wide43)) (combine (b:=45) (combine (b:=44) (one wide44) (one wide45)) (one wide46)))) (combine (b:=53) (combine (b:=50) (combine (b:=48) (combine (b:=47) (one wide47) (one wide48)) (combine (b:=49) (one wide49) (one wide50))) (combine (b:=52) (combine (b:=51) (one wide51) (one wide52)) (one wide53))) (combine (b:=56) (combine (b:=55) (combine (b:=54) (one wide54) (one wide55)) (one wide56)) (combine (b:=58) (combine (b:=57) (one wide57) (one wide58)) (one wide59))))))
end SharpT.Frontier.Nine.Ordering.Support.Fee
