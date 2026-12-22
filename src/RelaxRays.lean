import RelaxCone
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
namespace Pair
open Finset
def ray (i : Fin 4) : Bridge.V :=
  ⟨(if i.val = 0 then 1 else 0),
   (if i.val = 1 then 1 else 0),
   (if i.val = 2 then 1 else 0),
   (if i.val = 3 then 1 else 0),
   by split <;> norm_num,by split <;> norm_num,by split <;> norm_num,by split <;> norm_num⟩
def weights (v : Bridge.V) : Fin 4 → ℝ := ![v.a,v.b,v.c,v.d]

lemma weights_nn (v : Bridge.V) (i : Fin 4) : 0 ≤ weights v i := by
  fin_cases i <;> simp [weights,v.ha,v.hb,v.hc,v.hd]

lemma ray_pos (i : Fin 4) : 0 < Bridge.A (ray i) := by
  fin_cases i <;> norm_num [ray,Bridge.A,Bridge.B,Bridge.C]

structure Blend (w : Fin 4 → ℝ) (v : Bridge.V) (f : Fin 4 → Bridge.V) : Prop where
  ha : Mix w v.a (fun i => (f i).a)
  hb : Mix w v.b (fun i => (f i).b)
  hc : Mix w v.c (fun i => (f i).c)
  hd : Mix w v.d (fun i => (f i).d)

lemma splitRay (v : Bridge.V) : Blend (weights v) v ray := by
  constructor <;> norm_num [Mix,Fin.sum_univ_succ,weights,ray]

variable {w : Fin 4 → ℝ} {v : Bridge.V} {f : Fin 4 → Bridge.V}

lemma Blend.sumC (h : Blend w v f) : Mix w (Bridge.C v) (fun i => Bridge.C (f i)) :=
  h.hc.add h.hd

lemma Blend.sumB (h : Blend w v f) : Mix w (Bridge.B v) (fun i => Bridge.B (f i)) :=
  h.hb.add h.sumC

lemma Blend.sumA (h : Blend w v f) : Mix w (Bridge.A v) (fun i => Bridge.A (f i)) :=
  h.ha.add h.sumB

lemma Blend.step (h : Blend w v f) (s : Bridge.Side) (j : ℕ) :
    Blend w (Bridge.move s j v) (fun i => Bridge.move s j (f i)) := by
  refine ⟨?_,h.ha,h.hb.add (h.hc.scale s.w),
    (h.hc.scale (1-s.w)).add h.hd⟩
  have a := (h.sumB.scale (if 1 ≤ j then s.v else 0)).add
    (h.sumC.scale (if 2 ≤ j then s.v^2 else 0))
  exact a.add (h.hd.scale (if 3 ≤ j then Bridge.extra s else 0))

lemma Blend.pay (h : Blend w v f) (s : Bridge.Side) (j : ℕ) :
    Mix w (Bridge.P s j v) (fun i => Bridge.P s j (f i)) := by
  have a := (h.sumA.add (h.sumB.scale (U s.v-1))).add (h.sumC.scale (s.v^2/U s.v))
  simp only [Bridge.P]
  split
  · exact a
  exact h.sumA.add (h.sumB.scale (R s.v-1))

lemma blendWord (s : Bridge.Side) (n m : ℕ) (v : Bridge.V) :
    Blend (weights v) (Bridge.applyWord s n m v)
      (fun i => Bridge.applyWord s n m (ray i)) := by
  induction n generalizing m with
  | zero => exact splitRay _
  | succ n ih => exact (ih (m/4)).step s (m%4)

lemma blendStart (s : Bridge.Side) (q : Bridge.H) (v : Bridge.V) :
    Blend (weights (chosen v)) (SecondPath.start s q v) (fun i => SecondPath.start s q (ray i)) := by
  have y (i : Fin 4) : chosen (ray i) = ray i := if_pos (ray_pos i)
  simp only [starting,y]
  exact blendWord _ _ _ _

end Pair

namespace Triple
open Finset
def ray (i : Fin 5) : Fifth.V :=
  ⟨(if i.val = 0 then 1 else 0),
   (if i.val = 1 then 1 else 0),
   (if i.val = 2 then 1 else 0),
   (if i.val = 3 then 1 else 0),
   (if i.val = 4 then 1 else 0),
   by split <;> norm_num,by split <;> norm_num,by split <;> norm_num,by split <;> norm_num,by split <;> norm_num⟩
def weights (v : Fifth.V) : Fin 5 → ℝ := ![v.a,v.b,v.c,v.d,v.e]

lemma weights_nn (v : Fifth.V) (i : Fin 5) : 0 ≤ weights v i := by
  fin_cases i <;> simp [weights,v.ha,v.hb,v.hc,v.hd,v.he]

lemma ray_pos (i : Fin 5) : 0 < Fifth.A (ray i) := by
  fin_cases i <;> norm_num [ray,Fifth.A,Fifth.B,Fifth.C,Fifth.E]

structure Blend (w : Fin 5 → ℝ) (v : Fifth.V) (f : Fin 5 → Fifth.V) : Prop where
  ha : Mix w v.a (fun i => (f i).a)
  hb : Mix w v.b (fun i => (f i).b)
  hc : Mix w v.c (fun i => (f i).c)
  hd : Mix w v.d (fun i => (f i).d)
  he : Mix w v.e (fun i => (f i).e)

lemma splitRay (v : Fifth.V) : Blend (weights v) v ray := by
  constructor <;> norm_num [Mix,Fin.sum_univ_succ,weights,ray]

variable {w : Fin 5 → ℝ} {v : Fifth.V} {f : Fin 5 → Fifth.V}

lemma Blend.sumE (h : Blend w v f) : Mix w (Fifth.E v) (fun i => Fifth.E (f i)) :=
  h.hd.add h.he

lemma Blend.sumC (h : Blend w v f) : Mix w (Fifth.C v) (fun i => Fifth.C (f i)) :=
  h.hc.add h.sumE

lemma Blend.sumB (h : Blend w v f) : Mix w (Fifth.B v) (fun i => Fifth.B (f i)) :=
  h.hb.add h.sumC

lemma Blend.sumA (h : Blend w v f) : Mix w (Fifth.A v) (fun i => Fifth.A (f i)) :=
  h.ha.add h.sumB

lemma Blend.step (h : Blend w v f) (s : Fifth.Side) (j : ℕ) :
    Blend w (Fifth.move s j v) (fun i => Fifth.move s j (f i)) := by
  refine ⟨?_,h.ha,h.hb,h.hc.add (h.hd.scale s.w),
    (h.hd.scale (1-s.w)).add h.he⟩
  have a := (h.sumB.scale (if 1 ≤ j then s.v else 0)).add
    (h.sumC.scale (if 2 ≤ j then s.v^2 else 0))
  have a := a.add (h.sumE.scale (if 3 ≤ j then s.v^3 else 0))
  exact a.add (h.he.scale (if 4 ≤ j then Fifth.extra s else 0))

lemma Blend.pay (h : Blend w v f) (s : Fifth.Side) (j : ℕ) :
    Mix w (Route.P s j v) (fun i => Route.P s j (f i)) := by
  have a := (h.sumA.add (h.sumB.scale (U s.v-1))).add (h.sumC.scale (s.v^2/U s.v))
  simp only [Route.P]
  split
  · exact ((h.sumA.add (h.sumB.scale (Fifth.W s.v-1))).add
      (h.sumC.scale (Fifth.more4 s))).add (h.sumE.scale (Fifth.last4 s))
  exact a

lemma blendWord (s : Fifth.Side) (n m : ℕ) (v : Fifth.V) :
    Blend (weights v) (Fifth.applyWord s n m v)
      (fun i => Fifth.applyWord s n m (ray i)) := by
  induction n generalizing m with
  | zero => exact splitRay _
  | succ n ih => exact (ih (m/5)).step s (m%5)

lemma blendStart (s : Fifth.Side) (q : Route.H) (v : Fifth.V) :
    Blend (weights (chosen v)) (Route.start s q v) (fun i => Route.start s q (ray i)) := by
  have y (i : Fin 5) : chosen (ray i) = ray i := if_pos (ray_pos i)
  simp only [starting,y]
  exact blendWord _ _ _ _

end Triple

end SharpT.Frontier.Nine.Ordering.Support.Relax
