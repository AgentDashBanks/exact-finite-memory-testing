import Frontier.Telescope
import Frontier.NextCorner
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

variable {x p : ℝ}
def value (x α β t : ℝ) := (log x + α + t*(log x - β))/2
def Fixed (x α β t : ℝ) := ∀ (s : Word) (n : ℕ), Lad s → Live s n → 0 < n →
    log (Z s x⁻¹ n) - n*α ≤ t * (log (Z s x n) - n*β)
lemma fromBound (xp : 0 < x) {α β t K : ℝ}
    (b : ∀ s n, Live s n → log (Z s x⁻¹ n)-n*α-t*(log (Z s x n)-n*β) ≤ K) :
    Fixed x α β t := by
  intro s n hs h _
  by_contra! z
  have pos := sub_pos.mpr z
  obtain ⟨k,hk⟩ := exists_nat_gt (K / (log (Z s x⁻¹ n)-n*α-t*(log (Z s x n)-n*β)))
  obtain ⟨_,_,v,hv,l,a,c,_⟩ := times_has xp (pack_of xp hs h) k
  have u := congrArg log a
  have w := congrArg log c
  simp only [gain,inv_inv, log_exp,
    log_mul (pow_pos xp _).ne' (Z_pos l (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos xp _).ne' (Z_pos h (inv_pos.mpr xp).le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos l xp.le).ne',
    log_mul (pow_pos (inv_pos.mpr xp) _).ne' (Z_pos h xp.le).ne',
    log_inv,log_pow,Nat.cast_mul] at u w
  have g := b v _ l
  rw [Nat.cast_mul] at g
  linarith only [g,u,congrArg (t*·) w,(div_lt_iff₀ pos).mp hk]

lemma upper (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) (xl : 2 ≤ x)
    {α β t : ℝ} (tp : 0 ≤ t)
    (cert : Fixed x α β t) : exponent p ≤ value x α β t := by
  have xp : 0 < x := by linarith
  let S := {y : Point | y.2 ≤ 2*value x α β t + t*y.1}
  have closed : IsClosed S := isClosed_le continuous_snd
    (continuous_const.add (continuous_const.mul continuous_fst))
  have conv : Convex ℝ S := by
    intro u hu v hv a c ha hc ac
    change u.2 ≤ 2*value x α β t + t*u.1 at hu
    change v.2 ≤ 2*value x α β t + t*v.1 at hv
    change a*u.2+c*v.2 ≤ 2*value x α β t + t*(a*u.1+c*v.1)
    linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hc,
      congrArg (· * (2*value x α β t)) ac]
  have sub : whole x ⊆ S := by
    apply closure_minimal _ closed
    apply Set.iUnion_subset
    intro m
    apply convexHull_min _ conv
    rintro _ ⟨n,hn,_,s,hs,h,rfl⟩
    have np : (0:ℝ)<n := by exact_mod_cast hn
    change (blockPoint x s n).2 ≤ 2*value x α β t+t*(blockPoint x s n).1
    simp only [blockPoint,gain,inv_inv,log_mul (pow_pos (inv_pos.mpr xp) n).ne' (Z_pos h xp.le).ne',
      log_mul (pow_pos xp n).ne' (Z_pos h (inv_pos.mpr xp).le).ne',log_pow,log_inv]
    rw [value,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    apply (div_le_iff₀ np).mpr
    rw [add_mul,mul_assoc (t) _ (n:ℝ),div_mul_cancel₀ _ np.ne']
    linarith only [cert s n hs h hn]
  obtain ⟨y,⟨hy,l⟩,eq⟩ := (exact_blocks hp hp1 e xl).1
  have v : y.2 ≤ 2*value x α β t + t*y.1 := sub hy
  change y.2=2*exponent p at eq
  linarith [mul_nonpos_of_nonneg_of_nonpos tp l]


end SharpT.Frontier.Nine.Bridge
