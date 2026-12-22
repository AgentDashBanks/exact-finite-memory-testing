import OrderingThree
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}

structure Jet (t : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  near : ∀ᶠ v in 𝓝 t, DifferentiableAt ℝ f v
  first : HasDerivAt f a t
  second : HasDerivAt (deriv f) b t

lemma jet_of {w : ℝ → ℝ} (h : ∀ᶠ v in 𝓝 t, HasDerivAt f (w v) v)
    (k : HasDerivAt w b t) : Jet t f (w t) b := by
  refine ⟨h.mono (fun v e => e.differentiableAt),h.self_of_nhds,?_⟩
  exact k.congr_of_eventuallyEq (h.mono fun v e => e.deriv)

lemma Jet.congr (h : Jet t f a b) (e : g =ᶠ[𝓝 t] f) : Jet t g a b := by
  refine ⟨?_,h.first.congr_of_eventuallyEq e,h.second.congr_of_eventuallyEq e.deriv⟩
  filter_upwards [h.near,eventually_eventually_nhds.mpr e] with x hx ex
  exact hx.congr_of_eventuallyEq ex

lemma jet_const (v : ℝ) : Jet t (fun _ => v) 0 0 :=
  jet_of (w:=fun _ => 0) (Eventually.of_forall fun x => hasDerivAt_const x v)
    (hasDerivAt_const t 0)

lemma jet_id : Jet t (fun x => x) 1 0 :=
  jet_of (w:=fun _ => 1) (Eventually.of_forall hasDerivAt_id') (hasDerivAt_const t 1)

variable {e : ℝ}
lemma Jet.add (h : Jet t f a b) (k : Jet t g d e) :
    Jet t (fun v => f v + g v) (a+d) (b+e) := by
  have r := jet_of (w:=fun x => deriv f x + deriv g x) (f:=fun v => f v+g v)
    ((h.near.and k.near).mono fun x m => m.1.hasDerivAt.add m.2.hasDerivAt) (h.second.add k.second)
  dsimp only at r
  rwa [h.first.deriv,k.first.deriv] at r

lemma Jet.sub (h : Jet t f a b) (k : Jet t g d e) :
    Jet t (fun v => f v - g v) (a-d) (b-e) := by
  have r := jet_of (w:=fun x => deriv f x - deriv g x) (f:=fun v => f v-g v)
    ((h.near.and k.near).mono fun x m => m.1.hasDerivAt.sub m.2.hasDerivAt) (h.second.sub k.second)
  dsimp only at r
  rwa [h.first.deriv,k.first.deriv] at r

lemma Jet.mul (h : Jet t f a b) (k : Jet t g d e) :
    Jet t (fun v => f v * g v) (a*g t+f t*d) (b*g t+2*a*d+f t*e) := by
  have r := jet_of (w:=fun x => deriv f x*g x+f x*deriv g x) (f:=fun v => f v*g v)
    ((h.near.and k.near).mono fun x m => m.1.hasDerivAt.mul m.2.hasDerivAt)
    ((h.second.mul k.first).add (h.first.mul k.second))
  dsimp only at r
  rw [h.first.deriv,k.first.deriv] at r
  convert r using 1
  ring

lemma Jet.exp (h : Jet t f a b) :
    Jet t (fun v => Real.exp (f v)) (Real.exp (f t)*a) (Real.exp (f t)*(a^2+b)) := by
  have r := jet_of (w:=fun x => Real.exp (f x)*deriv f x) (f:=fun v => Real.exp (f v))
    (h.near.mono fun x m => m.hasDerivAt.exp) (h.first.exp.mul h.second)
  dsimp only at r
  rw [h.first.deriv] at r
  convert r using 1
  ring

lemma Jet.log (h : Jet t f a b) (p : 0 < f t) :
    Jet t (fun v => Real.log (f v)) (a/f t) ((b*f t-a^2)/(f t)^2) := by
  have r := jet_of (w:=fun x => deriv f x/f x) (f:=fun v => Real.log (f v))
    ((h.near.and (h.first.continuousAt.eventually_ne p.ne')).mono
      fun x m => m.1.hasDerivAt.log m.2) (h.second.div h.first p.ne')
  dsimp only at r
  rw [h.first.deriv] at r
  convert r using 1
  ring

lemma Jet.reflect {x : ℝ} (h : Jet (-x) f a b) :
    Jet x (fun t => f (-t)) (-a) b := by
  have r := jet_of (w:=fun t => -(deriv f (-t))) (f:=fun t => f (-t))
    ((continuousAt_id.neg.eventually h.near).mono fun t m => by
      simpa [Function.comp_def] using m.hasDerivAt.comp t (hasDerivAt_id' t).neg)
    (show HasDerivAt (fun t => -(deriv f (-t))) b x by
      simpa [Function.comp_def] using (h.second.comp x (hasDerivAt_id' x).neg).neg)
  dsimp only at r
  rwa [h.first.deriv] at r

end SharpT.Frontier.Nine.Ordering.Support.Relax
