import Frontier.Cloud
noncomputable section
namespace SharpT.Frontier
open Real
def toll (x : ℝ) := -log (1-x⁻¹)
variable {x b r : ℝ} {m : ℕ}
lemma toll_nn (xl : 2 ≤ x) : 0 ≤ toll x := by
  have xp : 0 < x := by linarith
  exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith : 1 ≤ x)))
    (sub_le_self _ (inv_pos.mpr xp).le))
lemma truncate_law (xl : 2 ≤ x) (hm : 0 < m) (bp : 0 < b) (bl : b < 1)
    (h : ∀ y ∈ cloud x m, y.2 ≤ r+b*y.1) :
    Law x b (exp (r-(1+b)*log x+toll x/m)) := by
  have xp : 0 < x := by linarith
  have z := inv_pos.mpr xp
  have zh : x⁻¹ ≤ 1/2 := by rw [one_div]; exact (inv_le_inv₀ xp (by norm_num : (0:ℝ) < 2)).mpr xl
  have zp : 0 < 1-x⁻¹ := by linarith
  have u := h _ (unit_mem xp hm)
  change log x ≤ r+b*(-log x) at u
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have d := div_nonneg (toll_nn xl) mp.le
  let K := r-(1+b)*log x
  have localBound (s : Word) (i : ℕ) (hi : 0 < i) (le : i ≤ m) (hs : Lad s) (live : Live s i) :
      log (Z s x⁻¹ i) ≤ i*K+b*log (Z s x i) := by
    have k := h _ (show blockPoint x s i ∈ cloud x m from ⟨i,hi,le,s,hs,live,rfl⟩)
    have ip : (0:ℝ) < i := by exact_mod_cast hi
    simp only [blockPoint,gain,inv_inv,log_mul (pow_pos xp i).ne' (Z_pos live z.le).ne',
      log_mul (pow_pos z i).ne' (Z_pos live xp.le).ne',log_pow,log_inv] at k
    field_simp at k
    rw [div_le_div_iff_of_pos_right ip,one_div] at k
    unfold K
    linarith
  refine ⟨xl,bp,bl,one_le_exp_iff.mpr (by linarith),?_⟩
  intro n s hs live
  have a := Z_pos live z.le
  have v := Z_pos live xp.le
  apply (log_le_log_iff a (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,log_rpow v]
  change log _ ≤ n*(K+toll x/m)+_
  clear a v
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn]
  by_cases e : n ≤ m
  · linarith only [localBound s n hn e hs live,mul_nonneg (Nat.cast_nonneg n) d]
  obtain ⟨i,rfl⟩ : ∃ i, n=i+m := ⟨n-m,by omega⟩
  have li := live_le live (show i ≤ i+m by omega)
  have lt := crop_live live
  have a := ih i (by omega) li
  have v := localBound _ m hm le_rfl (crop_lad s i) lt
  obtain ⟨a1,a2⟩ := cut xp z zh hm li
  have t := log_le_log (Z_pos live z.le) a2
  have w := log_le_log (mul_pos (Z_pos li xp.le) (Z_pos lt xp.le)) a1
  rw [log_mul (Z_pos li xp.le).ne' (Z_pos lt xp.le).ne'] at w
  rw [log_mul (div_pos (Z_pos li z.le) zp).ne' (Z_pos lt z.le).ne',
    log_div (Z_pos li z.le).ne' zp.ne'] at t
  have cost : (m:ℝ)*(toll x/m)= -log (1-x⁻¹) := mul_div_cancel₀ _ mp.ne'
  rw [Nat.cast_add]
  linarith only [a,v,t,mul_le_mul_of_nonneg_left w bp.le,cost]
end SharpT.Frontier
