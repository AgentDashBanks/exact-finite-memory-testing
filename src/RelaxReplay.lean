import RelaxKernel
import RelaxTail
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair
def side (b : Bool) (x : ℝ) : Bridge.Side :=
  ⟨exp x,damp b x,exp_pos _,dampP _ _,dampL _ _⟩

structure Packet (t : ℝ) (b : Bool) (u : ℝ) (q : ℝ → Bridge.V) : Prop where
  h0 : Band t (fun x => Bridge.A (q x)) 0 u 2
  h1 : Band t (fun x => exp x * Bridge.B (q x)) 0 u 2
  h2 : Band t (fun x => exp x^2 * Bridge.C (q x)) 0 u 2
  ht : Band t (fun x => Bridge.extra (side b x) * (q x).d) 0 u 2

variable {b : Bool} {q : ℝ → Bridge.V}

lemma init (p : Valid b t) (v : Bridge.V) : Packet t b 4 (fun _ => v) := by
  refine ⟨band_base (Bridge.ann v) (by norm_num) (by norm_num),?_,?_,?_⟩
  · simpa using base_power (t:=t) (Bridge.bnn v) (i:=1) (u:=4) (by norm_num)
  · exact base_power (Bridge.cnn v) (by norm_num)
  exact ((tail_band p 3).mul (const_band v.hd)).widen (by norm_num) (by norm_num) (by norm_num)

lemma Packet.step (p : Valid b t) (hu : 0 ≤ u) (h : Packet t b u q) (j : ℕ) :
    Packet t b (u+1) (fun x => Bridge.move (side b x) j (q x)) := by
  have c : (0:ℝ) ≤ 2 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · have z := (h.h1.mask hu c j 1).add (h.h2.mask hu c j 2)
    apply (((z.add (h.ht.mask hu c j 3)).add h.h0).widen le_rfl (by linarith : u ≤ u+1) le_rfl).congr
    exact Eventually.of_forall fun x => by
      simp only [Bridge.ma,Bridge.digit,side,ite_mul,zero_mul]
  · simpa only [Bridge.mb] using raise_band h.h0
  · apply (raise_band h.h1).congr
    exact Eventually.of_forall fun x => by dsimp only; rw [Bridge.mc];ring
  · have y := ((damp_band p).mul h.ht).widen (by norm_num : (0:ℝ) ≤ 0+0)
      (by linarith : 1+u ≤ u+1) (by norm_num : (0:ℝ)+2 ≤ 2)
    apply ((raise_band h.h2).add y).congr
    exact Eventually.of_forall fun x => by
      have z := sub_pos.mpr (dampL b x)
      simp only [Bridge.move,Bridge.extra,side,Bridge.C]
      field_simp
      <;> ring

lemma replay (p : Valid b t) (v : Bridge.V) (n m : ℕ) :
    Packet t b (4+n) (fun x => Bridge.applyWord (side b x) n m v) := by
  induction n generalizing m with
  | zero => simpa [Bridge.applyWord] using init p v
  | succ n ih =>
    simpa only [Bridge.applyWord,Nat.cast_succ,←add_assoc] using
      (ih (m/4)).step p (by positivity) (m%4)

end Pair

namespace Triple
def side (b : Bool) (x : ℝ) : Fifth.Side :=
  ⟨exp x,damp b x,exp_pos _,dampP _ _,dampL _ _⟩

structure Packet (t : ℝ) (b : Bool) (u : ℝ) (q : ℝ → Fifth.V) : Prop where
  h0 : Band t (fun x => Fifth.A (q x)) 0 u 2
  h1 : Band t (fun x => exp x * Fifth.B (q x)) 0 u 2
  h2 : Band t (fun x => exp x^2 * Fifth.C (q x)) 0 u 2
  h3 : Band t (fun x => exp x^3 * Fifth.E (q x)) 0 u 2
  ht : Band t (fun x => Fifth.extra (side b x) * (q x).e) 0 u 2

variable {b : Bool} {q : ℝ → Fifth.V}

lemma init (p : Valid b t) (v : Fifth.V) : Packet t b 5 (fun _ => v) := by
  refine ⟨band_base (Fifth.ann v) (by norm_num) (by norm_num),?_,?_,?_,?_⟩
  · simpa using base_power (t:=t) (Fifth.bnn v) (i:=1) (u:=5) (by norm_num)
  · exact base_power (Fifth.cnn v) (by norm_num)
  · exact base_power (Fifth.enn v) (by norm_num)
  exact ((tail_band p 4).mul (const_band v.he)).widen (by norm_num) (by norm_num) (by norm_num)

lemma Packet.step (p : Valid b t) (hu : 0 ≤ u) (h : Packet t b u q) (j : ℕ) :
    Packet t b (u+1) (fun x => Fifth.move (side b x) j (q x)) := by
  have c : (0:ℝ) ≤ 2 := by norm_num
  refine ⟨?_,?_,?_,?_,?_⟩
  · have z := (h.h1.mask hu c j 1).add (h.h2.mask hu c j 2)
    have z := z.add (h.h3.mask hu c j 3)
    apply (((z.add (h.ht.mask hu c j 4)).add h.h0).widen le_rfl (by linarith : u ≤ u+1) le_rfl).congr
    exact Eventually.of_forall fun x => by
      simp only [Fifth.ma,Fifth.digit,side,ite_mul,zero_mul]
  · simpa only [Fifth.mb] using raise_band h.h0
  · apply (raise_band h.h1).congr
    exact Eventually.of_forall fun x => by dsimp only; rw [Fifth.mc];ring
  · apply (raise_band h.h2).congr
    exact Eventually.of_forall fun x => by dsimp only; rw [Fifth.me];ring
  · have y := ((damp_band p).mul h.ht).widen (by norm_num : (0:ℝ) ≤ 0+0)
      (by linarith : 1+u ≤ u+1) (by norm_num : (0:ℝ)+2 ≤ 2)
    apply ((raise_band h.h3).add y).congr
    exact Eventually.of_forall fun x => by
      have z := sub_pos.mpr (dampL b x)
      simp only [Fifth.move,Fifth.extra,side,Fifth.E]
      field_simp
      <;> ring

lemma replay (p : Valid b t) (v : Fifth.V) (n m : ℕ) :
    Packet t b (5+n) (fun x => Fifth.applyWord (side b x) n m v) := by
  induction n generalizing m with
  | zero => simpa [Fifth.applyWord] using init p v
  | succ n ih =>
    simpa only [Fifth.applyWord,Nat.cast_succ,←add_assoc] using
      (ih (m/5)).step p (by positivity) (m%5)

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
