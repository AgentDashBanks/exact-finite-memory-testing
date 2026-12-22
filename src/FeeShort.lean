import FeeStep
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
open Real Grade AnyWindow Packed Shift
set_option maxHeartbeats 4000000
variable {k j v d b m r t e l u w h : ℕ} {x : ℝ}

lemma Dpos : 0 < (D:ℝ) := by unfold D; norm_num
lemma cube (a : 6*D^2*r ≤ 6*D^3+6*D^2*h+3*D*h^2+h^3) :
    (r:ℝ)/D ≤ 1+(h:ℝ)/D+((h:ℝ)/D)^2/2+((h:ℝ)/D)^3/6 := by
  have p := Dpos
  have f : 6*(D:ℝ)^2*r ≤ 6*(D:ℝ)^3+6*(D:ℝ)^2*h+3*(D:ℝ)*(h:ℝ)^2+(h:ℝ)^3 :=
    by exact_mod_cast a
  norm_num [D] at f ⊢
  linarith only [f]

lemma calc_short (a : 101*(u+4)*h*4^j + (u+4)*w*101*4^j ≤ 400*h*4^j+(u+4)*w*100*(l+4)^j)
    (wp : 0 < w) :
    (1.01 - 4/((u:ℝ)+4))/((w:ℝ)/D) * ((h:ℝ)/D) ≤ (((l:ℝ)+4)/4)^j-1.01 := by
  have f : 101*((u:ℝ)+4)*h*4^j + ((u:ℝ)+4)*w*101*4^j ≤
      400*(h:ℝ)*4^j+((u:ℝ)+4)*w*100*((l:ℝ)+4)^j := by exact_mod_cast a
  have p := Dpos
  rw [div_pow, show (1.01:ℝ) = 101/100 by norm_num]
  norm_num [D] at f ⊢
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [f]

lemma short_ok {c : Cert} (kh : k ≤ 59) (hm : m ≤ k) (xp : 0 < x)
    (lo : (l:ℝ) ≤ 4*x) (hi : 4*x ≤ (u:ℝ)) (wp : 0 < w) (g : (w:ℝ)/D ≤ dg x k)
    (ok : short k l u w m j c = true) : Short x k (12*(k+1)) m j := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨p,a⟩,b⟩,f⟩ := ok
  have dp := Dpos
  refine ⟨(c.r:ℝ)/D,(c.h:ℝ)/D,by positivity,by positivity,cube a,?_,?_⟩
  · have q : 4/((u:ℝ)+4) ≤ 1/(1+x) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    have q1 : 1/(1+x) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have gh : chargeHi k x ≤ (1.01-4/((u:ℝ)+4))/((w:ℝ)/D) :=
      div_le_div₀ (by linarith) (by linarith) (by positivity) g
    apply (mul_le_mul_of_nonneg_right gh (by positivity : 0 ≤ (c.h:ℝ)/D)).trans
    apply (calc_short b wp).trans
    exact sub_le_sub (pow_le_pow_left₀ (by positivity) (by linarith) _) le_rfl
  apply sound kh lo hi xp hm f
  intro h0
  constructor
  · intro i ie
    simp only [val,credit,debit,h0,zero_add,if_pos ie,if_neg (show i≠k+1 by omega),
      Nat.add_zero,compareRow,headRow,Nat.cast_add]
    have eq : (D:ℝ)*((c.r:ℝ)/D) = c.r := mul_div_cancel₀ _ dp.ne'
    split_ifs <;> push_cast <;> linarith only [eq]
  simp [compareRow,headRow,show ¬ k+1 < m by omega]

end SharpT.Frontier.Nine.Ordering.Support.Fee
