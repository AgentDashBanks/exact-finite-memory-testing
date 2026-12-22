import RelaxJet
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}

def Band (t : ℝ) (f : ℝ → ℝ) (l u c : ℝ) : Prop :=
  0 ≤ f t ∧ ∃ s q : ℝ, Jet t f (f t*s) (f t*q) ∧ l ≤ s ∧ s ≤ u ∧
    s^2-c ≤ q ∧ q ≤ (l+u)*s-l*u+c

lemma Band.congr (h : Band t f l u c) (e : g =ᶠ[𝓝 t] f) : Band t g l u c := by
  obtain ⟨p,s,q,j,r⟩ := h
  unfold Band
  rw [e.self_of_nhds]
  exact ⟨p,s,q,j.congr e,r⟩

lemma const_band {x : ℝ} (p : 0 ≤ x) : Band t (fun _ => x) 0 0 0 := by
  refine ⟨p,0,0,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  simpa using (jet_const (t:=t) x)

lemma Band.widen (h : Band t f l u c) (hl : a ≤ l) (hu : u ≤ b) (hc : c ≤ d) :
    Band t f a b d := by
  obtain ⟨p,s,q,j,z,y,r,w⟩ := h
  refine ⟨p,s,q,j,hl.trans z,y.trans hu,by linarith,?_⟩
  linarith only [w,hc,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr y),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hl.trans z))]

lemma Band.mul (h : Band t f l u c) (k : Band t g a b d) :
    Band t (fun x => f x*g x) (l+a) (u+b) (c+d) := by
  obtain ⟨p,s,q,j,z,y,r,w⟩ := h
  obtain ⟨p',s',q',j',z',y',r',w'⟩ := k
  refine ⟨mul_nonneg p p',s+s',q+q'+2*s*s',?_,add_le_add z z',add_le_add y y',?_,?_⟩
  · convert j.mul j' using 1 <;> ring
  · linarith only [r,r']
  linarith only [w,w',mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr y'),
    mul_nonneg (sub_nonneg.mpr z') (sub_nonneg.mpr y)]

lemma Band.add (h : Band t f l u c) (k : Band t g l u c) :
    Band t (fun x => f x+g x) l u c := by
  obtain ⟨p,s,q,j,z,y,r,w⟩ := h
  obtain ⟨p',s',q',j',z',y',r',w'⟩ := k
  refine ⟨add_nonneg p p',?_⟩
  rcases (add_nonneg p p').eq_or_lt with e|e
  · have a : f t = 0 := by linarith
    have b : g t = 0 := by linarith
    refine ⟨s,q,?_,z,y,r,w⟩
    have t := j.add j'
    simpa only [a,b,zero_add,zero_mul] using t
  let v := (f t*s+g t*s')/(f t+g t)
  let b := (f t*q+g t*q')/(f t+g t)
  have sv : (f t+g t)*v = f t*s+g t*s' := mul_div_cancel₀ _ e.ne'
  have qb : (f t+g t)*b = f t*q+g t*q' := mul_div_cancel₀ _ e.ne'
  refine ⟨v,b,?_,?_,?_,?_,?_⟩
  · rw [sv,qb];exact j.add j'
  · apply le_of_mul_le_mul_left _ e
    linarith only [sv,mul_le_mul_of_nonneg_left z p,mul_le_mul_of_nonneg_left z' p']
  · apply le_of_mul_le_mul_left _ e
    linarith only [sv,mul_le_mul_of_nonneg_left y p,mul_le_mul_of_nonneg_left y' p']
  · apply le_of_mul_le_mul_left _ e
    linarith only [qb,congrArg (fun a => a*v) sv,
      mul_le_mul_of_nonneg_left r p,mul_le_mul_of_nonneg_left r' p',
      mul_nonneg p (sq_nonneg (s-v)),mul_nonneg p' (sq_nonneg (s'-v))]
  apply le_of_mul_le_mul_left _ e
  linarith only [qb,congrArg (fun a => a*(l+u)) sv,
    mul_le_mul_of_nonneg_left w p,mul_le_mul_of_nonneg_left w' p']

lemma Band.log_bound (h : Band t f l u c) (p : 0 < f t) :
    ∃ s q, Jet t (fun x => Real.log (f x)) s q ∧ l ≤ s ∧ s ≤ u ∧
    -c ≤ q ∧ q ≤ (u-l)^2/4+c := by
  obtain ⟨_,s,q,j,z,y,r,w⟩ := h
  refine ⟨s,q-s^2,?_,z,y,by linarith,?_⟩
  · convert j.log p using 1 <;> field_simp <;> ring
  linarith only [w,sq_nonneg (2*s-l-u)]

end SharpT.Frontier.Nine.Ordering.Support.Relax
