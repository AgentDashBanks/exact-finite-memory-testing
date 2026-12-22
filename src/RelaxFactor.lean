import RelaxBand
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}

lemma of_exp {s q : ℝ} (j : Jet t f s q) (p : l ≤ s) (r : s ≤ u) (b : -c ≤ q) (w : q ≤ c) :
    Band t (fun x => exp (f x)) l u c := by
  refine ⟨(exp_pos _).le,s,s^2+q,j.exp,p,r,by linarith,?_⟩
  linarith only [w,mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr r)]

lemma pow_band (i : ℕ) : Band t (fun x => exp x^i) (i:ℝ) i 0 := by
  have j : Jet t (fun x => (i:ℝ)*x) i 0 := by
    simpa using ((jet_const (t:=t) (i:ℝ)).mul jet_id)
  simpa only [exp_nat_mul] using of_exp j le_rfl le_rfl (c:=0) (by norm_num) le_rfl

lemma band_base {x : ℝ} (p : 0 ≤ x) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    Band t (fun _ => x) 0 u c := (const_band p).widen le_rfl hu hc

lemma raise_band (h : Band t f 0 u c) : Band t (fun v => exp v*f v) 0 (u+1) c := by
  have y : Band t exp 1 1 0 := by simpa using pow_band (t:=t) 1
  exact (y.mul h).widen (by norm_num) (by linarith) (by linarith)

lemma Band.mask (h : Band t f 0 u c) (hu : 0 ≤ u) (hc : 0 ≤ c) (j m : ℕ) :
    Band t (fun v => if m ≤ j then f v else 0) 0 u c := by
  by_cases e : m ≤ j
  · simpa only [if_pos e] using h
  simp only [if_neg e]
  exact band_base (by norm_num) hu hc

def damp (b : Bool) (v : ℝ) := if b = true ∧ v < 0 then exp v else 0

lemma dampP (b : Bool) (v : ℝ) : 0 ≤ damp b v := by unfold damp;split <;> positivity
lemma dampL (b : Bool) (v : ℝ) : damp b v < 1 := by
  unfold damp;split
  · rename_i h;exact exp_lt_one_iff.mpr h.2
  exact zero_lt_one

def Valid (b : Bool) (t : ℝ) := b = true → exp t ≤ 1/2

lemma damp_eq {b : Bool} (p : Valid b t) :
    damp b =ᶠ[𝓝 t] (fun v => if b then exp v else 0) := by
  cases b
  · exact Eventually.of_forall fun v => by simp [damp]
  have h : t < 0 := exp_lt_one_iff.mp (by linarith [p rfl])
  filter_upwards [gt_mem_nhds h] with v hv
  simp [damp,hv]

lemma damp_band {b : Bool} (p : Valid b t) : Band t (damp b) 0 1 0 := by
  apply Band.congr _ (damp_eq p)
  cases b
  · exact band_base (x:=0) le_rfl zero_le_one le_rfl
  exact of_exp jet_id zero_le_one le_rfl (by norm_num) le_rfl

end SharpT.Frontier.Nine.Ordering.Support.Relax
