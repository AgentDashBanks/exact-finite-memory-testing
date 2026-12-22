import SupportBeta
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Middle
open Real Finset Grade AnyWindow
set_option maxHeartbeats 3000000
variable {k h : ℕ} {x R : ℝ} {y : ℕ → ℝ}
def residue (k : ℕ) (I J : ℝ → ℝ) (t : ℝ) := I t - beta k t*J t

def drift (k : ℕ) (I' J J' : ℝ → ℝ) (t : ℝ) :=
  I' t - (betaD k t*J t + beta k t*J' t)

def bend (k : ℕ) (I'' J J' J'' : ℝ → ℝ) (t : ℝ) :=
  I'' t - (beta k t*J'' t + 2*betaD k t*J' t + betaDD k t*J t)

structure Regular (a b h v c : ℝ) (I J I' J' I'' J'' : ℝ → ℝ) : Prop where
  d1 : ∀ t ∈ Set.Icc a b, HasDerivAt I (I' t) t
  d2 : ∀ t ∈ Set.Icc a b, HasDerivAt I' (I'' t) t
  e1 : ∀ t ∈ Set.Icc a b, HasDerivAt J (J' t) t
  e2 : ∀ t ∈ Set.Icc a b, HasDerivAt J' (J'' t) t
  bounds : ∀ t ∈ Set.Icc a b, -c ≤ I'' t ∧ |J t| ≤ h ∧ |J' t| ≤ v ∧ |J'' t| ≤ c

variable {a b h₀ v c : ℝ} {I J I' J' I'' J'' : ℝ → ℝ}

lemma drift_deriv (l : 2 ≤ k) (u : k ≤ 3)
    (e : Regular a b h₀ v c I J I' J' I'' J'') (t : ℝ) (m : t ∈ Set.Icc a b) :
    HasDerivAt (drift k I' J J') (bend k I'' J J' J'' t) t := by
  convert (e.d2 t m).sub (((beta_dd l u t).mul (e.e1 t m)).add
    ((beta_d l u t).mul (e.e2 t m))) using 1
  unfold bend
  ring

theorem lift2 (l : 2 ≤ exp a)
    (e : Regular a b 4 34 85 I J I' J' I'' J'') :
    ConvexOn ℝ (Set.Icc a b) (fun t => residue 2 I J t + 450*t^2) := by
  apply Two.lifted (K:=drift 2 I' J J') (T:=bend 2 I'' J J' J'')
  · intro t m
    exact (e.d1 t m).sub ((beta_d (by decide : 2 ≤ 2) (by decide) t).mul (e.e1 t m))
  · exact drift_deriv (by decide) (by decide) e
  intro t m
  obtain ⟨i,j,d,w⟩ := e.bounds t m
  obtain ⟨r,s,q⟩ := beta_limits2 (l.trans (exp_le_exp.mpr m.1))
  exact Two.curvature i j d w (r.trans (by norm_num)) s q

theorem lift3 (l : 3 ≤ exp a)
    (e : Regular a b 7 44 160 I J I' J' I'' J'') :
    ConvexOn ℝ (Set.Icc a b) (fun t => residue 3 I J t + 1300*t^2) := by
  apply Three.lifted (K:=drift 3 I' J J') (T:=bend 3 I'' J J' J'')
  · intro t m
    exact (e.d1 t m).sub ((beta_d (by decide : 2 ≤ 3) (by decide) t).mul (e.e1 t m))
  · exact drift_deriv (by decide) (by decide) e
  intro t m
  obtain ⟨i,j,d,w⟩ := e.bounds t m
  obtain ⟨r,s,q⟩ := beta_limits3 (l.trans (exp_le_exp.mpr m.1))
  exact Three.curvature i j d w (r.trans (by norm_num)) s q

end SharpT.Frontier.Nine.Ordering.Support.Middle
