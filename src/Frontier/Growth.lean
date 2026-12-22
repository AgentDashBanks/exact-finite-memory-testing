import Frontier.Three
noncomputable section
namespace SharpT.Frontier.Nine
open Real Grade Filter Topology
variable {x v p : ℝ}

def steps (k : ℕ) : Word := fun i => min i k
lemma valid {k : ℕ} (hk : 0 < k) (n : ℕ) : Live (steps k) n :=
  fun _ h _ => lt_min h hk

lemma mono {k : ℕ} (hk : 0 < k) (hv : 0 < v) (n : ℕ) :
    1 ≤ Z (steps k) v n := by
  induction n with
  | zero => simp
  | succ n ih => exact ih.trans (up (s:=steps k) (lt_min (by omega) hk) hv.le)

lemma recursion {k : ℕ} (hk : k=2 ∨ k=3) (n : ℕ) :
    Z (steps k) v (n+3) = Z (steps k) v (n+2)+v*Z (steps k) v (n+1)+
      (if k=2 then 0 else v^2)*Z (steps k) v n := by
  rw [recur v (by omega : 0<n+3),show steps k (n+3)=k by unfold steps; omega]
  rcases hk with rfl|rfl
  · rw [next,next,part0]; norm_num
  · rw [next,next,next,part0]; norm_num; ring

def root (k : ℕ) (v : ℝ) := if k=2 then R v else U v
lemma characteristic {k : ℕ} (hv : 0 < v) :
    root k v ^ 3 = root k v ^ 2 + v*root k v + (if k=2 then 0 else v^2) := by
  unfold root
  split
  · linear_combination R v * R_eq hv
  · have e := (spec hv).2
    have p := Upos hv
    unfold residual at e
    field_simp at e
    apply mul_left_cancel₀ p.ne'
    linarith

lemma bounds {k : ℕ} (hk : k=2 ∨ k=3) (hv : 0 < v) (n : ℕ) :
    root k v ^ n ≤ root k v ^ 2 * Z (steps k) v n ∧ Z (steps k) v n ≤ root k v ^ n := by
  have kt : 0 < k := by omega
  have b : R v ≤ root k v := by unfold root; split; exact le_rfl; exact (RU hv).le
  have a := (R_gt hv).trans_le b
  have c := mono kt hv n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [pow_zero,Z0,mul_one]; constructor <;> nlinarith
    | 1 =>
      rw [recur v (by decide : 0<1),show steps k 1 = 1 by unfold steps; omega,next]
      simp; constructor <;> nlinarith
    | 2 =>
      have one : Z (steps k) v 1 = 1 := by
        rw [recur v (by decide : 0<1),show steps k 1 = 1 by unfold steps; omega,next]; simp
      refine ⟨le_mul_of_one_le_right (sq_nonneg _) c,?_⟩
      rw [recur v (by decide : 0<2),show steps k 2=2 by unfold steps; omega,next,next,part0,one,Z0]
      nlinarith [pow_le_pow_left₀ (R_pos hv).le b 2,R_eq hv,R_gt hv]
    | n+3 =>
      have y := ih (n+2) (by omega) (mono kt hv _)
      have u := ih (n+1) (by omega) (mono kt hv _)
      have w := ih n (by omega) (mono kt hv _)
      have e : root k v ^ (n+3) = root k v ^ (n+2)+v*root k v^(n+1)+
          (if k=2 then 0 else v^2)*root k v ^ n := by
        rw [pow_add,characteristic hv,pow_add,pow_add]; ring
      have h : 0 ≤ (if k=2 then 0 else v^2) := by split <;> positivity
      rw [e,recursion hk n]
      constructor
      · linarith only [y.1,mul_le_mul_of_nonneg_left u.1 hv.le,mul_le_mul_of_nonneg_left w.1 h]
      exact add_le_add (add_le_add y.2 (mul_le_mul_of_nonneg_left u.2 hv.le))
        (mul_le_mul_of_nonneg_left w.2 h)

lemma rateZ {k : ℕ} (hk : k=2 ∨ k=3) (hv : 0 < v) :
    Tendsto (fun n : ℕ => log (Z (steps k) v n)/n) atTop (𝓝 (log (root k v))) := by
  have rp : 0 < root k v := by unfold root; split; exact R_pos hv; exact Upos hv
  have low : Tendsto (fun n : ℕ => log (root k v) - 2*log (root k v)/n) atTop
      (𝓝 (log (root k v))) := by
    simpa using (tendsto_const_nhds (x:=log (root k v))).sub
      ((tendsto_const_nhds (x:=2*log (root k v))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have zp := Z_pos (valid (show 0<k by omega) n) hv.le
    have h := log_le_log (pow_pos rp _) (bounds hk hv n).1
    rw [log_mul (pow_pos rp _).ne' zp.ne', log_pow,log_pow] at h
    field_simp
    push_cast at h
    apply (div_le_div_iff_of_pos_right np).mpr
    linarith
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have h := log_le_log (Z_pos (valid (show 0<k by omega) n) hv.le) (bounds hk hv n).2
  rw [log_pow] at h
  exact (div_le_iff₀ np).mpr (by linarith)

lemma limitPoint {k : ℕ} (hk : k=2 ∨ k=3) (hx : 0 < x) :
    (log (root k x)-log x,log x+log (root k x⁻¹)) ∈ whole x := by
  have a := (rateZ hk hx).sub (tendsto_const_nhds (x:=log x))
  have b := (tendsto_const_nhds (x:=log x)).add (rateZ hk (inv_pos.mpr hx))
  apply isClosed_closure.mem_of_tendsto (a.prodMk_nhds b)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have l := valid (show 0<k by omega) n
  apply subset_closure
  apply Set.mem_iUnion.mpr
  refine ⟨n,subset_convexHull ℝ _ (show _ ∈ cloud x n from
    ⟨n,hn,le_rfl,steps k,fun i => min_le_left i k,l,?_⟩)⟩
  simp only [blockPoint,gain,inv_inv,log_mul (pow_pos (inv_pos.mpr hx) n).ne' (Z_pos l hx.le).ne',
    log_mul (pow_pos hx n).ne' (Z_pos l (inv_pos.mpr hx).le).ne',log_pow,log_inv]
  ext <;> dsimp <;> field_simp <;> ring

end SharpT.Frontier.Nine
