import Frontier.BridgeMix
import Frontier.BridgeUpper
noncomputable section
namespace SharpT.Frontier.Nine.Ordering
open Real Grade AnyWindow
set_option maxHeartbeats 1200000
variable {x p a b c d t θ : ℝ} {k : ℕ}

def slope (x : ℝ) (k : ℕ) : ℝ :=
  (log (L x⁻¹ (k+1))-log (L x⁻¹ k))/(log (L x (k+1))-log (L x k))

lemma mix (ha : (a,b) ∈ whole x) (hc : (c,d) ∈ whole x)
    (hd : d = θ + t*c)
    (opp : (a ≤ 0 ∧ 0 < c) ∨ (0 ≤ a ∧ c < 0))
    (top : ∀ v : ℝ, ((0:ℝ),v) ∈ whole x → v ≤ θ) :
    b ≤ θ + t*a := by
  obtain ⟨e,f,he,hf,one,zero⟩ : ∃ e f : ℝ, 0 < e ∧ 0 ≤ f ∧ e+f=1 ∧ e*a+f*c=0 := by
    rcases opp with ⟨al,cp⟩|⟨ap,cl⟩
    · have h : 0 < c-a := by linarith
      exact ⟨c/(c-a),-a/(c-a),div_pos cp h,div_nonneg (by linarith) h.le,
        by field_simp; ring, by field_simp; ring⟩
    · have h : 0 < a-c := by linarith
      exact ⟨-c/(a-c),a/(a-c),div_pos (by linarith) h,div_nonneg ap h.le,
        by field_simp; ring, by field_simp; ring⟩
  have z := wholeConvex x ha hc he.le hf one
  change (e*a+f*c,e*b+f*d) ∈ whole x at z
  rw [zero] at z
  apply le_of_mul_le_mul_left _ he
  linarith only [top _ z,congrArg (f*·) hd,congrArg (· * θ) one,congrArg (t*·) zero]

lemma strict (xp : 0 < x) (hk : 0 < k) (lo : (k:ℝ) < x) (hi : x < (k:ℝ)+1) :
    L x k < x ∧ x < L x (k+1) := by
  obtain ⟨l,h⟩ := bracketL xp hk lo.le hi.le
  have d (n : ℕ) : AnyWindow.total x x n = n := by simp [AnyWindow.total,div_self xp.ne']
  constructor
  · apply lt_of_le_of_ne l
    intro e
    have v := (specL xp hk).2
    rw [e,d] at v
    exact lo.ne v
  · apply lt_of_le_of_ne h
    intro e
    have v := (specL xp (Nat.succ_pos k)).2
    rw [←e,d] at v
    push_cast at v
    exact hi.ne v.symm

theorem exact_iff (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (hk : 2 ≤ k) (lo : (k:ℝ) < x) (hi : x < (k:ℝ)+1) :
    exponent p = prediction x k ↔
    Bridge.Fixed x (log (L x⁻¹ k)) (log (L x k)) (slope x k) := by
  have xl : 2 ≤ x := le_trans (by exact_mod_cast hk) lo.le
  have xp : 0 < x := by linarith
  have kp : 0 < k := by omega
  have dg := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  have df := sub_pos.mpr (log_lt_log (lp (inv_pos.mpr xp) kp) (grow (inv_pos.mpr xp) kp))
  constructor
  · intro eq
    have top (v : ℝ) (h : ((0:ℝ),v) ∈ whole x) : v ≤ 2*prediction x k := by
      rw [←eq]
      exact (exact_blocks hp hp1 e xl).2 ⟨_,⟨h,le_rfl⟩,rfl⟩
    have under (u v : ℝ) (h : (u,v) ∈ whole x) : v ≤ 2*prediction x k+slope x k*u := by
      obtain ⟨l,r⟩ := strict xp kp lo hi
      rcases le_total u 0 with hl|hr
      · refine mix h (AnyWindow.limitPoint (Nat.succ_pos k) xp) ?_ (Or.inl ⟨hl,sub_pos.mpr (log_lt_log xp r)⟩) top
        have d : slope x k*(log (L x (k+1))-log (L x k)) =
            log (L x⁻¹ (k+1))-log (L x⁻¹ k) := div_mul_cancel₀ _ dg.ne'
        change _ = 2*((log x+log (L x⁻¹ k)+slope x k*(log x-log (L x k)))/2)+_
        linarith only [d]
      · refine mix h (AnyWindow.limitPoint kp xp) ?_ (Or.inr ⟨hr,sub_neg.mpr (log_lt_log (lp xp kp) l)⟩) top
        unfold slope prediction
        ring
    intro w n hw live hn
    have h : blockPoint x w n ∈ whole x :=
      subset_closure (Set.mem_iUnion.mpr ⟨n,subset_convexHull ℝ _
        (show blockPoint x w n ∈ cloud x n from ⟨n,hn,le_rfl,w,hw,live,rfl⟩)⟩)
    have z := under _ _ h
    simp only [blockPoint,gain,inv_inv,log_mul (pow_pos (inv_pos.mpr xp) n).ne' (Z_pos live xp.le).ne',
      log_mul (pow_pos xp n).ne' (Z_pos live (inv_pos.mpr xp).le).ne',log_pow,log_inv] at z
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [←mul_div_assoc] at z
    have j := (div_le_iff₀ np).mp z
    rw [add_mul,div_mul_cancel₀ _ np.ne'] at j
    unfold prediction slope at j
    unfold slope
    linarith only [j]
  · intro cert
    have u := Bridge.upper hp hp1 e xl (div_pos df dg).le cert
    exact le_antisymm u (AnyWindow.achievable hp hp1 e hk lo.le hi.le)

theorem strict_improvement_iff (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (hk : 2 ≤ k) (lo : (k:ℝ) < x) (hi : x < (k:ℝ)+1) :
    prediction x k < exponent p ↔
    ∃ (w : Word) (n : ℕ), Lad w ∧ Live w n ∧ 0 < n ∧
      slope x k*(log (Z w x n)-n*log (L x k)) < log (Z w x⁻¹ n)-n*log (L x⁻¹ k) := by
  have z := not_congr (exact_iff hp hp1 e hk lo hi)
  have h : prediction x k < exponent p ↔ ¬ exponent p = prediction x k := by
    have := AnyWindow.achievable hp hp1 e hk lo.le hi.le
    exact ⟨fun u v => u.ne v.symm,fun a => lt_of_le_of_ne this (Ne.symm a)⟩
  rw [h,z]
  unfold Bridge.Fixed
  push_neg
  rfl
#print axioms strict_improvement_iff
end SharpT.Frontier.Nine.Ordering

