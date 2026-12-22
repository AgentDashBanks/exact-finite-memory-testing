import Frontier.Split

noncomputable section
namespace SharpT.Frontier
open Finset Real Grade

def Blocks (x z a w : ℝ) := ∀ n : ℕ, ∀ s : Word, Lad s → Live s n →
    Z s z n ^ a ≤ w^n * Z s x n

variable {x z c d a w : ℝ}

set_option maxHeartbeats 900000 in
theorem block_induction (t : Tilt x z c d a w) : Blocks x z a w := by
  have hx : 0 < x := by linarith [t.x2]
  have hz := t.zp
  have wp := zero_lt_one.trans_le t.wl
  have ap := zero_lt_one.trans_le t.al
  have m1 := mul_pos ap t.one
  have m2 := mul_neg_of_pos_of_neg ap t.two
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs live
  have cut {i : ℕ} (hi : i < n) := ih i hi s hs (live_le live hi.le)
  have trim {i j : ℕ} (hi : i < n) (j0 : 0 < j) (ji : j ≤ i) :
      part s z i j ^ a ≤ w^i*part s x i j := by
    have h : Lad (Function.update s i j) := by
      intro k
      by_cases e : k=i
      · subst k; simpa using ji
      rw [Function.update_of_ne e]
      exact hs k
    have g : Live (Function.update s i j) i := by
      intro k hk ki
      by_cases e : k=i
      · subst k; simpa using j0
      rw [Function.update_of_ne e]
      exact live k hk (by omega)
    rw [(part_eq s z i j).resolve_right (by omega),(part_eq s x i j).resolve_right (by omega)]
    exact ih i hi _ h g
  cases n
  · simp
  rename_i n
  have sn := hs (n+1)
  have ps := live (n+1) (by omega) le_rfl
  by_cases h1 : s (n+1)=1
  · rw [recur z (by omega : 0<n+1),recur x (by omega : 0<n+1),h1,next,next,
        part0,part0,mul_zero,mul_zero,add_zero,add_zero]
    exact (cut (by omega : n<n+1)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ t.wl (by omega : n≤n+1)) (Z_nonneg hx.le))
  have two : 2 ≤ s (n+1) := by omega
  have pn := Z_pos (live_le live (show n ≤ n+1 by omega)) hz.le
  by_cases big : 3 ≤ s (n+1)
  · obtain ⟨i,eq⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
    subst n
    change 3 ≤ s (i+3) at big
    change s (i+3) ≤ i+3 at sn
    let j := s (i+3)-1
    have re (v : ℝ) : Z s v (i+3)=Z s v (i+2)+v*part s v (i+2) j := by
      rw [recur v (by omega : 0 < i+3), show s (i+3)=j+1 by unfold j; omega,next]
    rw [re,re]
    have ju := trim (i:=i+2) (j:=j) (by omega) (by unfold j; omega) (by unfold j; omega)
    refine binary_step t (e:=1) (part_nn hz.le) pn ju (cut (by omega)) (by omega) (by omega) ?_
    have bound := window live hz.le t.zh big
    rw [re] at bound
    have u : z*(1-z^2)/(1+z*(1-z^2)) ≤
        z*part s z (i+2) j/(Z s z (i+2)+z*part s z (i+2) j) := by
      have p := part_nn (s:=s) (n:=i+2) (w:=j) hz.le
      have z1 := t.zh
      have hh : 0 < 1-z^2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [bound]
    rw [pow_one]
    exact t.win.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_right u _) m1.le) _)
  have re (v : ℝ) : Z s v (n+1)=Z s v n+v*Z s v (n-1) := by
    have e : s (n+1)=2 := by omega
    rw [recur v (by omega : 0 < n+1),e,next]
    have b : part s v n 1 = Z s v (n-1) := by
      cases n with
      | zero => omega
      | succ k => rw [next,part0,mul_zero,add_zero,Nat.add_sub_cancel]
    rw [b]
  rw [re,re]
  have n0 : 0<n := by omega
  have prev := live n n0 (by omega)
  have l := hs n
  have pu := Z_pos (live_le live (show n-1 ≤ n+1 by omega)) hz.le
  by_cases high : z*c^2 ≤ z*Z s z (n-1)/(Z s z n+z*Z s z (n-1))
  · refine binary_step t (e:=0) pu.le pn (cut (by omega)) (cut (by omega))
      (by omega) (by omega) ?_
    rw [pow_zero]
    exact le_add_of_nonneg_right (mul_nonneg m1.le (sub_nonneg.mpr high))
  have prev2 : 2 ≤ s n := by
    by_cases small : 2 ≤ s n
    · exact small
    have e : Z s z n=Z s z (n-1) := by
      rw [recur z n0,show s n=1 by omega]
      cases n with
      | zero => omega
      | succ i => rw [next,part0,mul_zero,add_zero,Nat.add_sub_cancel]
    exfalso
    apply high
    rw [e,le_div_iff₀ (by positivity)]
    have cp := t.cp
    have le : c ≤ 1 := by linarith [t.ce,show 0 ≤ z*c^2 by positivity]
    have lc : c^2+z*c^2 ≤ 1 := by nlinarith [t.ce]
    linarith only [mul_le_mul_of_nonneg_left lc (mul_pos hz pu).le]
  obtain ⟨i,eq⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  subst n
  simp only [Nat.add_sub_cancel] at *
  by_cases small : s (i+2)=2
  · have b (v : ℝ) : Z s v (i+2)=Z s v (i+1)+v*Z s v i := by
      rw [recur v (by omega : 0 < i+2),small,next,next,part0,mul_zero,add_zero]
    rw [b] at high
    rw [b,b]
    refine triple_step t (e:=0) pu (Z_nonneg hz.le) (cut (by omega)) (cut (by omega))
      (by omega) (by omega) ?_
    rw [pow_zero]
    exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos m2.le
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge high) (by positivity))))
  let j := s (i+2)-1
  have b (v : ℝ) : Z s v (i+2)=Z s v (i+1)+v*part s v (i+1) j := by
    rw [recur v (by omega : 0 < i+2),show s (i+2)=j+1 by unfold j; omega,next]
  rw [b,b]
  refine triple_step t (e:=1) pu (part_nn hz.le) (cut (by omega))
    (trim (by omega) (by unfold j; omega) (by unfold j; omega)) (by omega) (by omega) ?_
  have u : z*Z s z (i+1)/(Z s z (i+2)+z*Z s z (i+1)) ≤ z/(1+z*(1-z^2)+z) := by
    have win : (1+z*(1-z^2))*Z s z (i+1) ≤ Z s z (i+2) := by
      cases i with
      | zero => omega
      | succ i =>
        have ii : 3 ≤ s (i+1+2) := by omega
        exact window (n:=i) (live_le live (by omega)) hz.le t.zh ii
    have hh : 0 < 1-z^2 := by nlinarith [t.zh]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left win hz.le]
  rw [b] at u
  rw [pow_one]
  apply t.lose.trans
  exact add_le_add_left (mul_le_mul_of_nonpos_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left u (by positivity)) _) m2.le) _

end SharpT.Frontier
