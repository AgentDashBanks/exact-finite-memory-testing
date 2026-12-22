import SupportSplice
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade
set_option maxHeartbeats 2600000

/-- Conditions on a binary history alone. Short and long prices refer to
    counterfactual window lengths, independent of the input word. -/
structure Profile (x : ℝ) (k n : ℕ) (u : Fin n → ℝ) (Y : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < Y j
  start : Y (k+2) = 1
  update : ∀ (j : Fin n), let t := k+2+(j.val+1); x*Y t = window Y t (if u j = 0 then k else k+1)
  short : ∀ (j : Fin n), u j = 0 → ∀ m, 0 < m → m < k →
      let t := k+2+(j.val+1)
      let q := 1/(1+x)
      let a := (1-q)*q^k
      slope x k*log (window Y t k/window Y t m) ≤ (1-q)*q^m-1.01*a
  long : ∀ (j : Fin n), u j = 1 →
      let t := k+2+(j.val+1)
      let q := 1/(1+x)
      let a := (1-q)*q^k
      1.03*(a*q) ≤ slope x k*log (1+q*Y (t-(k+2))/window Y t (k+1))

variable {k n h m : ℕ} {x : ℝ} {Y A B : ℕ → ℝ} {s : Word}

lemma Splice.common (a : Splice s x Y A (k+2) m n)
    (b : Splice s x Y B (k+2) (m+1) n) (xp : 0 < x) :
    Nonempty (Suffix A B x (k+2+(m+1)) (k+1) (k+2+n)) := by
  refine ⟨⟨xp,a.positive,b.positive,?_,fun t => t-min (k+2) (s (t-(k+2))),?_,?_,?_⟩⟩
  · intro j _ hj
    rw [a.prefixEq j (by omega),b.prefixEq j (by omega)]
  · intro t ht _
    change k+2+(m+1)-(k+1) ≤ t-min (k+2) (s (t-(k+2)))
    have bound := min_le_left (k+2) (s (t-(k+2)))
    omega
  · exact fun t l r => a.law _ (by omega) r
  · exact fun t l r => b.law _ l r

lemma Splice.next (a : Splice s x Y A h m n) (l : m < n) :
    x*A (h+(m+1)) = window Y (h+(m+1)) (min h (s (m+1))) := by
  rw [a.law _ (by omega) (by omega),Nat.add_sub_cancel_left]
  apply sum_congr rfl
  intro j hj
  have hi := (mem_Ico.mp hj).2
  exact a.prefixEq _ (by omega)

theorem exchange_step (a : Splice s x Y A (k+2) m n)
    (b : Splice s x Y B (k+2) (m+1) n) (xp : 0 < x)
    (sp : 0 ≤ slope x k) (live : Live s n) (l : m < n)
    (ref : Profile x k n (bitAt s k) Y) :
    let q := 1/(1+x)
    let p := 1-q
    let w := p*q^k
    1.03*credit q w k (s (m+1))-fee p q w k (s (m+1)) ≤
      slope x k*(log (A (k+2+n))-log (B (k+2+n))) := by
  let i : Fin n := ⟨m,l⟩
  let t := k+2+(m+1)
  let N := k+2+n
  have tn : t ≤ N := by unfold t N;omega
  have sm := live (m+1) (by omega) l
  have eqA : x*A t = window Y t (min (k+2) (s (m+1))) := a.next l
  have eqB : x*B t = window Y t (if bitAt s k i = 0 then k else k+1) := by
    rw [b.prefixEq _ le_rfl]
    exact ref.update i
  obtain ⟨C⟩ := a.common b xp
  have same (h : A t = B t) : 0 ≤ slope x k*(log (A N)-log (B N)) := by
    have e := C.short tn h.le
    rw [h,div_self (b.positive _ tn).ne',log_one,neg_zero] at e
    exact mul_nonneg sp e
  dsimp only
  by_cases z : s (m+1) ≤ k
  · have u : bitAt s k i = 0 := if_neg (not_lt.mpr z)
    rw [if_pos (show bitAt s k i = 0 from u)] at eqB
    rw [min_eq_right (by omega : s (m+1) ≤ k+2)] at eqA
    unfold credit fee
    rw [if_neg (by omega : ¬ k+1 < s (m+1)),mul_zero,zero_sub]
    rcases z.eq_or_lt with e|e
    · rw [if_neg e.not_lt,neg_zero]
      apply same
      apply mul_left_cancel₀ xp.ne'
      rw [eqA,eqB,e]
    rw [if_pos e]
    have h : A t ≤ B t := by
      apply le_of_mul_le_mul_left _ xp
      rw [eqA,eqB]
      exact window_mono _ _ _ _ z (fun j _ => (ref.pos j).le)
    have g := mul_le_mul_of_nonneg_left (C.short tn h) sp
    have rat : B t/A t = window Y t k / window Y t (s (m+1)) := by
      rw [←eqA,←eqB,mul_div_mul_left _ _ xp.ne']
    change slope x k * -log (B t/A t) ≤ slope x k*(log (A N)-log (B N)) at g
    rw [rat,mul_neg] at g
    exact (neg_le_neg (ref.short i u _ sm e)).trans g
  have u : bitAt s k i = 1 := if_pos (lt_of_not_ge z)
  rw [if_neg (show bitAt s k i ≠ 0 by rw [u];norm_num)] at eqB
  unfold fee credit
  rw [if_neg (by omega : ¬ s (m+1) < k),sub_zero]
  by_cases lg : k+1 < s (m+1)
  · rw [if_pos lg]
    rw [min_eq_left (by omega : k+2 ≤ s (m+1))] at eqA
    let X := window Y t (k+1)
    have pos : 0 < X := by unfold X; rw [←eqB]; exact mul_pos xp (b.positive _ tn)
    have y : window Y t (k+2) = X+Y (t-(k+2)) := by
      have st : t-(k+1) = t-(k+2)+1 := by unfold t;omega
      unfold X window
      rw [st,←sum_Ico_consecutive _ (Nat.le_succ (t-(k+2))) (by unfold t;omega :
          t-(k+2)+1 ≤ t),sum_Ico_succ_top le_rfl,Ico_self,sum_empty,zero_add,add_comm]
    have atA : A t = (X+Y (t-(k+2)))/x := by
      rw [eq_div_iff xp.ne',mul_comm,eqA,y]
    have atB : B t = X/x := by rw [eq_div_iff xp.ne',mul_comm,eqB]
    have tot : ∑ j ∈ Ico (t-(k+1)) t, B j = X := by
      apply sum_congr rfl
      intro j hj
      exact b.prefixEq j (mem_Ico.mp hj).2.le
    exact (ref.long i u).trans
      (mul_le_mul_of_nonneg_left (C.long tn pos (ref.pos _).le atA atB tot) sp)
  rw [if_neg lg,mul_zero]
  apply same
  apply mul_left_cancel₀ xp.ne'
  rw [eqA,eqB,show s (m+1)=k+1 by omega,min_eq_right (by omega : k+1 ≤ k+2)]

end SharpT.Frontier.Nine.Ordering.Support
