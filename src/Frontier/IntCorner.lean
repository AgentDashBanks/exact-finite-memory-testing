import Frontier.IntNear
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {p r a b₁ b₂ : ℝ}

lemma dBase (hp : 0<p) (ph : p<1) (op : 0<odds p) (k : ℕ) (r : ℝ) :
    DifferentiableAt ℝ (base k r) p := by
  exact ((((c_odd ph).log op.ne').sub (differentiableAt_id.log hp.ne')).sub
    (d_center hp ph k r)).div_const _

lemma dShift (ph : p<1) (op : 0<odds p) (k : ℕ) :
    ∃ t : ℝ, 0<t ∧ HasDerivAt (fun u => shift k (odds u)) t p := by
  have d := hasDerivAt_id' p
  have g : 0 < 1-p := by linarith
  have u : HasDerivAt odds (1/(1-p)^2) p := by
    convert d.div (d.const_sub 1) g.ne' using 1
    ring
  exact ⟨2*(1/(1-p)^2/odds p)/(k+1:ℝ),by positivity,
    (((u.log op.ne').sub_const (log k)).const_mul (2:ℝ)).div_const _⟩

lemma conclude (hp : 0<p) (ph : p<1) (op : 0<odds p)
    (ho : odds p=k) (low : base k r p ≤ exponent p)
    (a : touch k p r b₁) (b : touch k p r b₂) (lt : b₁<b₂) :
    exponent p = base k r p ∧ ¬DifferentiableAt ℝ exponent p ∧
    (∀ y : ℝ, exponent p < y → ∀ᶠ u in 𝓝 p, exponent u < y) := by
  have z : shift k (odds p)=0 := by simp [shift,ho]
  have v := a.self_of_nhds
  rw [z,mul_zero,add_zero] at v
  have db := dBase hp ph op k r
  obtain ⟨t,tp,dt⟩ := dShift ph op k
  refine ⟨le_antisymm v low,?_,?_⟩
  · intro h
    have d := (db.sub h).hasDerivAt
    have flat (c : ℝ) (hc : touch k p r c) : deriv (base k r - exponent) p + c/2*t=0 := by
      have u : IsLocalMin (fun v => (base k r-exponent) v + c/2*shift k (odds v)) p := by
        filter_upwards [hc] with w hw
        change base k r p-exponent p+c/2*shift k (odds p) ≤ base k r w-exponent w+c/2*shift k (odds w)
        rw [z]
        linarith only [low,hw]
      exact u.hasDerivAt_eq_zero (d.add (dt.const_mul (c/2)))
    linarith only [flat _ a,flat _ b,mul_lt_mul_of_pos_right lt tp]
  intro y hy
  have e : base k r p + b₁/2*shift k (odds p)<y := by rw [z,mul_zero,add_zero];exact low.trans_lt hy
  have c := db.continuousAt.add (dt.const_mul (b₁/2)).continuousAt
  filter_upwards [a,c.eventually (gt_mem_nhds e)] with w hw h
  exact hw.trans_lt h

lemma twoSupports (hm : 4≤m) (hp : 1/2<p) (ph : p<1)
    (ho : odds p=(m:ℝ)+1) (eq : a=p*(1-p)^(m+1))
    (hr : 0<r) (hl : r<1) (root : (1-r)*r^(m+1)=p*(1-p)^(m+1))
    (cl : ((m+1:ℕ):ℝ)*((1-r)/r)<1)
    (lo : -log r < 1.02*a) (hi : -log r / factor (m+1) r < 1.03*a) :
    ∃ b₁ b₂ : ℝ, touch (m+1) p r b₁ ∧ touch (m+1) p r b₂ ∧ b₁<b₂ := by
  have hq : 0<1-p := by linarith
  have pr : 0<p := by linarith
  have ap : 0<a := by rw [eq];positivity
  have e : ((m:ℝ)+2)*(1-p)=1 := by
    unfold odds at ho
    have j := (div_eq_iff hq.ne').mp ho
    linarith
  have g (c : ℝ) (l : 1.03≤c) (h : c≤1.04) : touch (m+1) p r (slope m a c) := by
    obtain ⟨u,v⟩ := sharpAt hm pr hq (by linarith) e eq l h hr hl root lo hi
    have cp : 0<c := by linarith
    exact nearby hm hp ph ho hr hl cl (by unfold slope;positivity) u v
  refine ⟨_,_,g 1.03 le_rfl (by norm_num),g 1.04 (by norm_num) le_rfl,?_⟩
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num : (1.03:ℝ)<1.04)
    ap) (by positivity)

end SharpT.Frontier.Integers
