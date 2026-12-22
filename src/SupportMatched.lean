import SupportBend
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Real Grade AnyWindow
set_option maxHeartbeats 2400000

lemma cancel_gap {x : ℝ} (xp : 0 < x) (k : ℕ) (kp : 0 < k) :
    log (L x⁻¹ (k+1))-log (L x⁻¹ k) -
      slope x k*(log (L x (k+1))-log (L x k)) = 0 := by
  have d := sub_pos.mpr (log_lt_log (lp xp kp) (grow xp kp))
  unfold slope
  rw [div_mul_cancel₀ _ d.ne',sub_self]

namespace Route
lemma triple (s : Fifth.Side) (q : Fifth.V) {j : ℕ} (h : j ≠ 3) :
    P s 2 (Fifth.move s 2 q) = U s.v * P s j q := by
  have p := Upos s.vp
  have e : U s.v ^ 3 = U s.v ^ 2 + s.v*U s.v + s.v^2 := by
    simpa [root] using characteristic (k:=3) s.vp
  simp only [P,if_neg h,if_neg (show (2:ℕ) ≠ 3 by decide),Fifth.ma,Fifth.mb,Fifth.mc,Fifth.digit]
  norm_num
  field_simp
  linear_combination - Fifth.B q * e

lemma quad (s : Fifth.Side) (q : Fifth.V) :
    P s 3 (Fifth.move s 3 q) = Fifth.W s.v * P s 3 q := Fifth.p4 s q 3
end Route

namespace SecondPath

def matched (e : Edge) :=
  (e.2.1.val = 1 ∧ Bridge.code e.1 % 4 ≠ 2) ∨
  (e.2.1.val = 2 ∧ Bridge.code e.1 % 4 = 2)

lemma start_positive (s : Bridge.Side) (q : Bridge.H) (v : Bridge.V) : 0 < Bridge.A (start s q v) := by
  have pos (n m : ℕ) : 0 < Bridge.A (Bridge.applyWord s n m Bridge.seed) := by
    induction n generalizing m with
    | zero => norm_num [Bridge.applyWord,Bridge.A,Bridge.B,Bridge.C,Bridge.seed]
    | succ n ih =>
      rw [Bridge.applyWord,Bridge.ma]
      exact (ih _).trans_le (le_add_of_nonneg_left (Bridge.move _ _ _).ha)
  unfold start
  dsimp only
  split
  · assumption
  exact pos _ _

lemma pure_reward (e : Edge) (h : matched e) (s : Bridge.Side) (v : Bridge.V) :
    Bridge.reward s (start s e.1 v) (Bridge.code e.1) e.2.1.val (L s.v 2) =
      if e.2.1.val = 2 then log (L s.v 3) - log (L s.v 2) else 0 := by
  have p := start_positive s e.1 v
  unfold Bridge.reward
  rcases h with ⟨a,d⟩|⟨a,d⟩
  · rw [a,if_neg (by decide),Bridge.p2 _ _ d,
      log_mul (R_pos s.vp).ne' (Bridge.pp _ _ p).ne',L_two s.vp]
    ring
  rw [a,if_pos rfl,d,Bridge.p3,log_mul (Upos s.vp).ne' (Bridge.pp _ _ p).ne',
    Middle.cubic_root s.vp]
  ring

theorem matched_zero (e : Edge) (h : matched e) (t : ℝ) : score e t = 0 := by
  unfold score
  dsimp only
  split
  · rename_i u
    rw [show L (exp t)⁻¹ 2 = L (Bridge.Zside u).v 2 from rfl,
      show L (exp t) 2 = L (Bridge.Xside u).v 2 from rfl,
      pure_reward e h,pure_reward e h]
    split
    · exact cancel_gap (exp_pos t) 2 (by decide)
    ring
  rfl

end SecondPath

namespace Route

def matched (e : Edge) :=
  (e.2.1.val = 2 ∧ code e.1 % 5 ≠ 3) ∨
  (e.2.1.val = 3 ∧ code e.1 % 5 = 3)

lemma start_positive (s : Fifth.Side) (q : H) (v : Fifth.V) : 0 < Fifth.A (start s q v) := by
  have pos (n m : ℕ) : 0 < Fifth.A (Fifth.applyWord s n m Fifth.seed) := by
    induction n generalizing m with
    | zero => norm_num [Fifth.applyWord,Fifth.A,Fifth.B,Fifth.C,Fifth.seed,Fifth.E]
    | succ n ih =>
      rw [Fifth.applyWord,Fifth.ma]
      exact (ih _).trans_le (le_add_of_nonneg_left (Fifth.move _ _ _).ha)
  unfold start
  dsimp only
  split
  · assumption
  exact pos _ _

lemma pure_reward (e : Edge) (h : matched e) (s : Fifth.Side) (v : Fifth.V) :
    reward s (start s e.1 v) (code e.1) e.2.1.val (L s.v 3) =
      if e.2.1.val = 3 then log (L s.v 4) - log (L s.v 3) else 0 := by
  have p := start_positive s e.1 v
  unfold reward
  rcases h with ⟨a,d⟩|⟨a,d⟩
  · rw [a,if_neg (by decide),triple _ _ d,
      log_mul (Upos s.vp).ne' (pp _ _ p).ne',Middle.cubic_root s.vp]
    ring
  rw [a,if_pos rfl,d,quad,log_mul (Fifth.wp s.vp).ne' (pp _ _ p).ne',
    show L s.v 4 = Fifth.W s.v from rfl]
  ring

theorem matched_zero (e : Edge) (h : matched e) (t : ℝ) : score e t = 0 := by
  unfold score
  dsimp only
  split
  · rename_i u
    rw [show L (exp t)⁻¹ 3 = L (Fifth.Zside u).v 3 from rfl,
      show L (exp t) 3 = L (Fifth.Xside u).v 3 from rfl,
      pure_reward e h,pure_reward e h]
    split
    · exact cancel_gap (exp_pos t) 3 (by decide)
    ring
  rfl

end Route

end SharpT.Frontier.Nine.Ordering.Support
