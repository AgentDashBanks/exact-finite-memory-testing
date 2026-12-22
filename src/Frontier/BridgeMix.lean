import Frontier.BridgeAll
noncomputable section
namespace SharpT.Frontier.Nine.AnyWindow
open Real Grade Filter Topology
variable {x p : ℝ} {k : ℕ}

def prediction (x : ℝ) (k : ℕ) :=
  let f := log (L x⁻¹ k)
  let g := log (L x k)
  (log x+f+(log (L x⁻¹ (k+1))-f)/(log (L x (k+1))-g)*(log x-g))/2

lemma combined (hk : 0 < k) (xp : 0 < x) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    ((0:ℝ),2*prediction x k) ∈ whole x := by
  have d := sub_pos.mpr (log_lt_log (lp xp hk) (grow xp hk))
  obtain ⟨l,h⟩ := bracketL xp hk lo hi
  let a := (log (L x (k+1))-log x)/(log (L x (k+1))-log (L x k))
  let b := (log x-log (L x k))/(log (L x (k+1))-log (L x k))
  have m := wholeConvex x (limitPoint hk xp) (limitPoint (Nat.succ_pos k) xp)
    (show 0 ≤ a from div_nonneg (sub_nonneg.mpr (log_le_log xp h)) d.le)
    (show 0 ≤ b from div_nonneg (sub_nonneg.mpr (log_le_log (lp xp hk) l)) d.le)
    (by unfold a b; field_simp)
  convert m using 1
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,a,b,prediction] <;> field_simp <;> ring

theorem achievable (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p)
    (hk : 2 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) :
    prediction x k ≤ exponent p := by
  have xl : 2 ≤ x := le_trans (by exact_mod_cast hk) lo
  have h : 2*prediction x k ≤ 2*exponent p :=
    (exact_blocks hp hp1 e xl).2 ⟨_,⟨combined (by omega) (by linarith) lo hi,le_rfl⟩,rfl⟩
  linarith

theorem through80 (pl : 3/4 ≤ p) (ph : p ≤ 4/5) :
    prediction (odds p) 3 ≤ exponent p := by
  have q : 0 < 1-p := by linarith
  apply achievable (by linarith) (by linarith) (div_mul_cancel₀ _ q.ne') (by decide)
  · apply (le_div_iff₀ q).mpr; push_cast; linarith
  · apply (div_le_iff₀ q).mpr; push_cast; linarith
#print axioms achievable
#print axioms through80
end SharpT.Frontier.Nine.AnyWindow
