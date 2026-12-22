import Frontier.IntHeight
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


lemma contRoot (hk : 0<k) (hv : 0<x) : ContinuousAt (fun v => L v k) x := by
  have ev := lt_mem_nhds hv
  have eq (t : ℝ) (p : 0<t) : AnyWindow.total t (L t k) k = L t k := (specL p hk).2
  have c (a : ℝ) (ha : 0 < a) : ContinuousAt (fun w => AnyWindow.total w a k) x := by
    unfold AnyWindow.total; fun_prop
  apply tendsto_order.mpr
  constructor
  · intro a h
    by_cases ha : 0 < a
    · have d : a < AnyWindow.total x a k := h.trans_le ((eq x hv).ge.trans (dec hv ha h.le k))
      filter_upwards [ev,(c a ha).eventually (lt_mem_nhds d)] with w hw hd
      change a < AnyWindow.total w a k at hd
      by_contra! l
      linarith only [dec hw (lp hw hk) l k,eq w hw,l,hd]
    filter_upwards [ev] with w hw
    exact lt_of_le_of_lt (le_of_not_gt ha) (lp hw hk)
  · intro a h
    have d : AnyWindow.total x a k < a := (dec hv (lp hv hk) h.le k).trans_lt ((eq x hv).le.trans_lt h)
    filter_upwards [ev,(c a ((lp hv hk).trans h)).eventually (gt_mem_nhds d)] with w hw hd
    change AnyWindow.total w a k < a at hd
    by_contra! l
    linarith only [dec hw ((lp hv hk).trans h) l k,eq w hw,l,hd]

lemma predictCont (hk : 0<k) (hv : 0<x) : ContinuousAt (fun v => prediction v k) x := by
  have d := sub_pos.mpr (log_lt_log (lp hv hk) (grow hv hk))
  have a := (contRoot hk hv).log (lp hv hk).ne'
  have b := (contRoot (Nat.succ_pos k) hv).log (lp hv (Nat.succ_pos k)).ne'
  have c := ((contRoot hk (inv_pos.mpr hv)).comp (continuousAt_id.inv₀ hv.ne')).log
    (lp (inv_pos.mpr hv) hk).ne'
  have e := ((contRoot (Nat.succ_pos k) (inv_pos.mpr hv)).comp (continuousAt_id.inv₀ hv.ne')).log
    (lp (inv_pos.mpr hv) (Nat.succ_pos k)).ne'
  have l := continuousAt_id.log hv.ne'
  exact ((l.add c).add (((e.sub c).div (b.sub a) d.ne').mul (l.sub a))).div_const _

lemma selfL (hk : 0<k) : L k k=k := by
  have xp : (0:ℝ)<k := by positivity
  have d : AnyWindow.total k k k = (k:ℝ) := by simp [AnyWindow.total,div_self xp.ne']
  have e := (specL xp hk).2
  rcases lt_trichotomy (L k k) (k:ℝ) with l|l|l
  · linarith [dec xp (lp xp hk) l.le k]
  · exact l
  · linarith [dec xp xp l.le k]

def endpoint (k : ℕ) := (log k+log (L (k:ℝ)⁻¹ k))/2

lemma fromRight (hk : 0<k) : prediction k k = endpoint k := by
  simp [prediction,endpoint,selfL hk]

lemma fromLeft (hm : 0<m) : prediction (m+1:ℕ) m = endpoint (m+1) := by
  have xp : (0:ℝ)<↑(m+1:ℕ) := by positivity
  have d := sub_pos.mpr (log_lt_log (lp xp hm) (grow xp hm))
  rw [selfL (by omega : 0<m+1)] at d
  unfold prediction endpoint
  dsimp only
  rw [selfL (by omega : 0<m+1),div_mul_cancel₀ _ d.ne']
  ring

lemma lowerLimit {p : ℝ} (hm : 2≤m) (hp : 1/2<p) (ph : p<1)
    (ho : odds p=((m+1:ℕ):ℝ)) (a : ℝ) (al : a < endpoint (m+1)) :
    ∀ᶠ u in 𝓝 p, a < exponent u := by
  have xp : 0<odds p := by rw [ho];positivity
  have l : (m:ℝ)<odds p := by rw [ho];push_cast;linarith
  have h : odds p< ↑(m+1:ℕ)+1 := by rw [ho];linarith
  have o : ContinuousAt odds p := continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
  have L : a < prediction (odds p) m := by rw [ho,fromLeft (by omega)];exact al
  have R : a < prediction (odds p) (m+1) := by rw [ho,fromRight (by omega)];exact al
  filter_upwards [lt_mem_nhds hp,gt_mem_nhds ph,o.eventually (lt_mem_nhds l),o.eventually (gt_mem_nhds h),
    ((predictCont (by omega : 0<m) xp).comp o).eventually (lt_mem_nhds L),
    ((predictCont (by omega : 0<m+1) xp).comp o).eventually (lt_mem_nhds R)] with u up uh g j i v
  have e : odds u*(1-u)=u := div_mul_cancel₀ _ (by linarith)
  rcases le_total (odds u) ↑(m+1:ℕ) with q|q
  · push_cast at q
    exact lt_of_lt_of_le i (AnyWindow.achievable up uh e hm g.le q)
  exact lt_of_lt_of_le v (AnyWindow.achievable up uh e (by omega : 2≤m+1) q j.le)

end SharpT.Frontier.Integers
