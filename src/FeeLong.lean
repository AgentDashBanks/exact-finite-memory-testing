import FeeShort
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Fee
open Real Grade AnyWindow Packed Shift
set_option maxHeartbeats 4000000
variable {k j v d b m r t e l u w h : ℕ} {x : ℝ}

lemma calcLong (a : 103*(D*(l+4)+4*t)*w + 404*D*t ≤ 100*(l+4)*D*t) :
    1.03*(1+4/((l:ℝ)+4)*((t:ℝ)/D))*((w:ℝ)/D) ≤ (1-1.01*(4/((l:ℝ)+4)))*((t:ℝ)/D) := by
  have f : 103*((D:ℝ)*(l+4)+4*t)*w + 404*(D:ℝ)*t ≤ 100*((l:ℝ)+4)*D*t :=
    by exact_mod_cast a
  have p := Dpos
  rw [show (1.03:ℝ)=103/100 by norm_num,show (1.01:ℝ)=101/100 by norm_num]
  norm_num [D] at f ⊢
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right f (show 0 ≤ 100*((l:ℝ)+4)*1000000000000 by positivity)]

set_option maxRecDepth 12000
lemma first_interior (h0 : S v 0 = base) (i : ℕ) (ie : i ≤ k) :
    val k 0 0 (k+1) t e v 0 i ≤
      (D:ℝ) * compareRow 1 (pinRow (k+1)) ((t:ℝ)/D) (headRow (k+1)) i := by
  have dp := Dpos
  have eq : (D:ℝ)*((t:ℝ)/D) = t := mul_div_cancel₀ _ dp.ne'
  have cc : credit k 0 0 e v 0 i = base := by
    unfold credit
    rw [h0,zero_add,if_neg (show ¬i < 0 from Nat.not_lt_zero _),if_neg (show i≠k+1 by omega),Nat.add_zero]
  have db : debit k (k+1) t v (0+i) = base+t := by
    unfold debit
    rw [zero_add,if_pos ie,if_pos (show i<k+1 by omega)]
  rw [val,cc,db,Nat.cast_add,compareRow,pinRow,headRow,if_neg (show i≠k+1 by omega),
    if_pos (show i<k+1 by omega),mul_zero,mul_one,zero_sub,mul_neg,eq,←sub_sub,sub_self,zero_sub]

lemma first_end :
    (if (0:ℕ)=0 then (D:ℝ) else 0) ≤
      (D:ℝ)*compareRow 1 (pinRow (k+1)) ((t:ℝ)/D) (headRow (k+1)) (k+1) := by
  rw [if_pos rfl,compareRow,pinRow,headRow,if_pos rfl,if_neg (lt_irrefl _),
     mul_zero,mul_one,sub_zero,mul_one]

lemma longFirst : S v 0 = base →
    Enc k 0 0 (k+1) t D v 0 (compareRow 1 (pinRow (k+1)) ((t:ℝ)/D) (headRow (k+1))) := by
  intro h0
  exact ⟨first_interior h0,first_end⟩

lemma longScale {z : ℕ} (xp : 0 < x) (lo : (l:ℝ) ≤ 4*x) (gp : 0 < dg x k)
    (gg : dg x k ≤ (z:ℝ)/D)
    (b : 103*(D*(l+4)+4*t)*z + 404*D*t ≤ 100*(l+4)*D*t) :
    1.03*(1+1/(1+x)*((t:ℝ)/D)) ≤ chargeLo k x*((t:ℝ)/D) := by
  have dp := Dpos
  have q : 1/(1+x) ≤ 4/((l:ℝ)+4) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  conv_rhs => rw [chargeLo,div_mul_eq_mul_div]
  rw [le_div_iff₀ gp]
  refine (le_trans ?_ (le_trans (calcLong b) ?_))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right q (by positivity))) (by norm_num)) gg gp.le (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [q]

theorem prove {a z : ℕ} (hk : 4 ≤ k) (kh : k ≤ 59) (xp : 0 < x)
    (lo : (l:ℝ) ≤ 4*x) (hi : 4*x ≤ (u:ℝ))
    (ap : 0 < a) (g : (a:ℝ)/D ≤ dg x k) (gg : dg x k ≤ (z:ℝ)/D)
    (ok : Hit k l u a z) : Four x k (12*(k+1)) := by
  obtain ⟨s,y,c,t,v,f⟩ := ok
  simp only [success,long,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨⟨s1,s2⟩,s3⟩,b,w⟩ := f
  have dp := Dpos
  refine ⟨short_ok kh (by omega : k-1 ≤ k) xp lo hi ap g s1,
    short_ok kh (by omega : k-2 ≤ k) xp lo hi ap g s2,
    short_ok kh (by omega : 1 ≤ k) xp lo hi ap g s3,(t:ℝ)/D,by positivity,?_,?_⟩
  · exact longScale xp lo (lt_of_lt_of_le (by positivity) g) gg b
  exact sound kh lo hi xp (Nat.zero_le _) w longFirst

end SharpT.Frontier.Nine.Ordering.Support.Fee
