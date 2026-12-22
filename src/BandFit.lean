import BandBase
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.BandCheck
open Real Grade AnyWindow Finset
set_option maxHeartbeats 5000000
variable {k n i j : ℕ} {x y : ℝ} {a b : Box}

open Middle
lemma fit_seed {r : Seed} {l u : ℕ} (kp : 0 < k) (a : (l:ℝ) ≤ 8192*x) (b : 8192*x ≤ (u:ℝ))
    (ok : r.valid k l u = true) : Fit (r.data k) k x ∧ (r.data k).pass k = true := by
  simp only [Seed.valid,root_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨p,q⟩,s⟩,t⟩,lpos,cd,bc⟩,pass⟩ := ok
  have up : 0 < u := by exact_mod_cast (show (0:ℝ)<u by linarith [show (0:ℝ)<l by positivity])
  have cp : 0 < r.c := by have h := s;rw [testRoot,decide_eq_true_eq] at h;exact h.1
  have dp' : 0 < r.d := by have h := t;rw [testRoot,decide_eq_true_eq] at h;exact h.1
  have a' : (l:ℝ)/8192 ≤ x := by linarith
  have b' : x ≤ (u:ℝ)/8192 := by linarith
  have pl : (0:ℝ)<l/8192 := by positivity
  have pu : (0:ℝ)<u/8192 := by positivity
  have xp := pl.trans_le a'
  have sk := Nat.succ_pos k
  obtain ⟨h1,h2⟩ := testRoot_sound kp lpos p
  obtain ⟨h3,h4⟩ := testRoot_sound kp up q
  obtain ⟨h5,h6⟩ := testRoot_sound sk lpos s
  obtain ⟨h7,h8⟩ := testRoot_sound sk up t
  let T := x/L x k
  let S := x/L x (k+1)
  have ht : Holds r.T T := probe_box (h1.trans (root_mono kp pl a')) ((root_mono kp xp b').trans h4)
  have hs : Holds r.S S := probe_box (h5.trans (root_mono sk pl a')) ((root_mono sk xp b').trans h8)
  have de : 0 < dg x k := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have pos (v : ℕ) (vp : 0 < v) : 0 < probe v := by unfold probe scale18;positivity
  have low := log_gap_bounds kp pl h1 h6 (pos _ (by omega)) (by
    unfold probe
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cd) (by positivity))
  have high := log_gap_top kp pu h4 h7 (pos _ dp')
  have ib (v w : ℕ) (vp : 0 < v) : (bind v w).pos = true := by
    simp only [Box.pos,bind,decide_eq_true_eq]
    exact_mod_cast vp
  have yl := fourth_ok (((probe_exact r.a).div (probe_exact (r.c+1)) (ib _ _ (by omega))).sub one)
  have yr := third_ok (((probe_exact (r.b+1)).div (probe_exact r.d) (ib _ _ dp')).sub one)
  refine ⟨⟨ht,hs,⟨yl.1.trans (mul_le_mul_of_nonneg_right (low.trans (gap_mono kp pl a')) dp.le),
    (mul_le_mul_of_nonneg_right ((gap_mono kp xp b').trans high) dp.le).trans yr.2⟩,?_,price_ok kp⟩,pass⟩
  have sp : 0 < S := div_pos xp (lp xp sk)
  have sm : S ≤ T := div_le_div_of_nonneg_left xp.le (lp xp kp) (grow xp kp).le
  have big : T ≤ 2*S := by
    have m : probe (r.b+1) ≤ 2*probe r.c := by
      unfold probe
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast bc) (by positivity)
    exact (((root_mono kp xp b').trans h4).trans m).trans
      (mul_le_mul_of_nonneg_left (h5.trans (root_mono sk pl a')) (by norm_num))
  have t0 : 0 ≤ T/S-1 := sub_nonneg.mpr ((one_le_div sp).mpr sm)
  have t1 : T/S-1 ≤ 1 := by linarith only [(div_le_iff₀ sp).mpr big]
  have loge : dg x k = log (1+(T/S-1)) := by rw [show 1+(T/S-1)=T/S by ring];exact log_ratio kp xp
  have H := hs.mul (half_ok ((ht.div hs (ib _ _ cp)).sub one) t0 t1 loge de)
  rw [show S*((T/S-1)/dg x k)=(T-S)/dg x k by rw [←mul_div_assoc,mul_sub,mul_div_cancel₀ _ sp.ne',mul_one]] at H
  exact H
end SharpT.Frontier.Nine.Ordering.Support.BandCheck
