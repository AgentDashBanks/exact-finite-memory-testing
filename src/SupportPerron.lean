import SupportBinary
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Filter Topology
set_option maxHeartbeats 2600000

variable {n : ℕ} [NeZero n] (N : Fin n → ℕ)
def transfer (t : ℝ) (v : Fin n → ℝ) (i : Fin n) :=
  ∑ j ∈ range (N i), t^(j+1)*v (back n j i)

lemma continuous_transfer (i : Fin n) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => transfer N p.1 p.2 i) := by
  unfold transfer
  apply continuous_finset_sum
  intro j _
  exact (continuous_fst.pow _).mul ((continuous_apply _).comp continuous_snd)

lemma transfer_scale (a t : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    transfer N t (fun j => a*v j) i = a*transfer N t v i := by
  unfold transfer
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma transfer_add (t : ℝ) (v w : Fin n → ℝ) (i : Fin n) :
    transfer N t (fun j => v j+w j) i = transfer N t v i + transfer N t w i := by
  simp [transfer,mul_add,sum_add_distrib]

lemma transfer_pos {t : ℝ} (tp : 0 < t) (v : Fin n → ℝ)
    (vp : ∀ i, 0 ≤ v i) (i : Fin n) : 0 ≤ transfer N t v i :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (vp _)

lemma transfer_strict {t : ℝ} (tp : 0 < t) (v : Fin n → ℝ)
    (vp : ∀ i, 0 ≤ v i) (i : Fin n) (step : 0 < N i)
    (p : 0 < v (i-1)) : 0 < transfer N t v i := by
  apply sum_pos' (fun j _ => mul_nonneg (pow_pos tp (j+1)).le (vp _))
  refine ⟨0,mem_range.mpr step, mul_pos (by positivity) ?_⟩
  change 0 < v (i-((0+1:ℕ):Fin n))
  simpa using p

/-- At the smallest feasible tilt, a strict inequality cannot persist.
    An application of I+transfer retains each strict site and moves it
    to its successor as well. -/
lemma spread {t x : ℝ} (tp : 0 < t) (step : ∀ i, 0 < N i)
    (v : Fin n → ℝ) (vp : ∀ i, 0 ≤ v i) (sub : ∀ i, x*v i ≤ transfer N t v i)
    (i : Fin n) (sl : x*v i < transfer N t v i) (m : ℕ) :
    ∃ w : Fin n → ℝ, (∀ l, 0 ≤ w l) ∧ (∀ l, x*w l ≤ transfer N t w l) ∧
      ∀ j : ℕ, j ≤ m → x*w (i+j) < transfer N t w (i+j) := by
  induction m with
  | zero => exact ⟨v,vp,sub,fun j h => by simp [show j=0 by omega,sl]⟩
  | succ m ih =>
    obtain ⟨w,p,h,l⟩ := ih
    let r := fun j => transfer N t w j - x*w j
    have rp (j) : 0 ≤ r j := sub_nonneg.mpr (h j)
    let z := fun j => w j+transfer N t w j
    have id (j) : transfer N t z j - x*z j = r j+transfer N t r j := by
      have e : transfer N t r j =
          transfer N t (transfer N t w) j - x*transfer N t w j := by
        rw [←transfer_scale]
        simp [r,transfer,mul_sub,sum_sub_distrib]
      rw [e]
      unfold z
      rw [transfer_add]
      unfold r
      ring
    refine ⟨z,fun j => add_nonneg (p j) (transfer_pos N tp w p j),fun j => ?_,?_⟩
    · rw [←sub_nonneg,id]
      exact add_nonneg (rp _) (transfer_pos N tp r rp _)
    intro j hj
    rw [←sub_pos,id]
    by_cases le : j ≤ m
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (l j le)) (transfer_pos N tp r rp _)
    apply add_pos_of_nonneg_of_pos (rp _)
    apply transfer_strict N tp r rp _ (step _)
    rw [show j=m+1 by omega,Nat.cast_succ,←add_assoc,add_sub_cancel_right]
    exact sub_pos.mpr (l m le_rfl)

omit [NeZero n] in
lemma normalized {v : Fin n → ℝ} (vp : ∀ i, 0 ≤ v i) (ne : ∃ j, 0 < v j) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, c*v i ≤ 1) ∧ 1 ≤ ∑ i, c*v i := by
  obtain ⟨j,hj⟩ := ne
  have p : 0 < ∑ i, v i := sum_pos' (fun i _ => vp i) ⟨j,mem_univ j,hj⟩
  refine ⟨(∑ i, v i)⁻¹,inv_pos.mpr p,fun i => ?_,?_⟩
  · rw [inv_mul_le_iff₀ p,mul_one]
    exact single_le_sum (fun i _ => vp i) (mem_univ i)
  · rw [←mul_sum,inv_mul_cancel₀ p.ne']

theorem periodic_profile (step : ∀ i, 0 < N i) (x : ℝ) (xp : 0 < x) :
    ∃ (t : ℝ) (v : Fin n → ℝ), 0 < t ∧ (∀ i, 0 < v i) ∧
      ∀ i, x*v i = transfer N t v i := by
  let box := Set.Icc (0,(0 : Fin n → ℝ)) (x,(1 : Fin n → ℝ))
  let rows := ⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | x*p.2 i ≤ transfer N p.1 p.2 i}
  let S := box ∩ {p : ℝ × (Fin n → ℝ) | 1 ≤ ∑ i, p.2 i} ∩ rows
  have compact : IsCompact S := by
    apply IsCompact.inter_right
    · apply IsCompact.inter_right isCompact_Icc
      apply isClosed_le continuous_const
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_snd
    apply isClosed_iInter
    intro i
    exact isClosed_le (continuous_const.mul ((continuous_apply i).comp continuous_snd))
      (continuous_transfer N i)
  have ne : S.Nonempty := by
    refine ⟨(x,1),⟨⟨⟨xp.le,fun _ => zero_le_one⟩,le_rfl⟩,?_⟩,?_⟩
    · change 1 ≤ ∑ _i : Fin n, (1:ℝ)
      simpa using single_le_sum (s:=univ) (f:=fun _ : Fin n => (1:ℝ))
        (fun _ _ => zero_le_one) (mem_univ (0:Fin n))
    apply Set.mem_iInter.mpr
    intro i
    change x*1 ≤ transfer N x 1 i
    have e := single_le_sum (s:=range (N i)) (f:=fun j => x^(j+1)*(1:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (step i))
    simpa [transfer] using e
  obtain ⟨⟨t,v⟩,⟨⟨⟨⟨tp,vp⟩,⟨tx,_⟩⟩,mass⟩,sub⟩,least⟩ :=
    compact.exists_isMinOn ne continuous_fst.continuousOn
  have vv (i) : 0 ≤ v i := vp i
  have sub' (i) : x*v i ≤ transfer N t v i := Set.mem_iInter.mp sub i
  have nonzero : ∃ i, 0 < v i := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    change 1 ≤ ∑ i, v i at mass
    exact not_le_of_gt (show (0:ℝ)<1 by norm_num) (mass.trans (sum_nonpos fun i _ => h i))
  have pt : 0 < t := by
    apply lt_of_le_of_ne tp
    intro eq
    obtain ⟨i,hi⟩ := nonzero
    have l := (mul_pos xp hi).trans_le (sub' i)
    change (0:ℝ)=t at eq
    simp [←eq,transfer] at l
  have fixed (i : Fin n) : x*v i = transfer N t v i := by
    apply le_antisymm (sub' i)
    apply le_of_not_gt
    intro hgt
    obtain ⟨w,p,_,l⟩ := spread N pt step v vv sub' i hgt n
    have strictAll (j : Fin n) : x*w j < transfer N t w j := by
      have h := l (j-i).val (j-i).isLt.le
      rwa [Fin.cast_val_eq_self,add_comm i,sub_add_cancel] at h
    have wn : ∃ j, 0 < w j := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      have wz : w = 0 := funext fun j => le_antisymm (h j) (p j)
      have h0 := strictAll i
      simp [wz,transfer] at h0
    obtain ⟨c,cp,cw,cm⟩ := normalized p wn
    have e : ∀ᶠ s in 𝓝 t, ∀ j, x*w j < transfer N s w j := by
      apply eventually_all.mpr
      intro j
      have ct : Continuous (fun s => transfer N s w j) :=
        (continuous_transfer N j).comp (continuous_id.prodMk continuous_const)
      exact continuousAt_const.eventually_lt ct.continuousAt (strictAll j)
    obtain ⟨s,lt,ps,es⟩ := ((frequently_lt_nhds t).and_eventually
      ((lt_mem_nhds pt).and e)).exists
    have inj : (s,fun j => c*w j) ∈ S := by
      refine ⟨⟨⟨⟨ps.le,fun j => mul_nonneg cp.le (p j)⟩,⟨lt.le.trans tx,cw⟩⟩,cm⟩,?_⟩
      apply Set.mem_iInter.mpr
      intro j
      change x*(c*w j) ≤ transfer N s (fun j => c*w j) j
      rw [transfer_scale,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (es j).le cp.le
    exact not_le_of_gt lt (least inj)
  refine ⟨t,v,pt,?_,fixed⟩
  obtain ⟨i,hi⟩ := nonzero
  have all (m : ℕ) : 0 < v (i+m) := by
    induction m with
    | zero => simpa using hi
    | succ m ih =>
      apply pos_of_mul_pos_right _ xp.le
      rw [fixed]
      apply transfer_strict N pt v vv _ (step _)
      rw [Nat.cast_succ,←add_assoc,add_sub_cancel_right]
      exact ih
  intro j
  have h := all (j-i).val
  rwa [Fin.cast_val_eq_self,add_comm i,sub_add_cancel] at h

end SharpT.Frontier.Nine.Ordering.Support
