import SupportPerron
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support
open Finset Real Grade
set_option maxHeartbeats 2500000
variable {n : ℕ} [NeZero n] {k : ℕ}

lemma reverse_window (Y : ℕ → ℝ) (t m : ℕ) (le : m ≤ t) :
    window Y t m = ∑ j ∈ range m, Y (t-(j+1)) := by
  induction m with
  | zero => simp [window]
  | succ m ih =>
    rw [sum_range_succ,←ih (by omega)]
    unfold window
    rw [show t-m = t-(m+1)+1 by omega,
      ←sum_Ico_consecutive _ (Nat.le_succ (t-(m+1))) (by omega : t-(m+1)+1 ≤ t),
      sum_Ico_succ_top le_rfl,Ico_self,sum_empty,zero_add,add_comm]

def profileY (h : ℕ) (t : ℝ) (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  t^h/v (-1)*v ((j:Fin n)-(h:Fin n)-1)/t^j

lemma profileY_pos {t : ℝ} {v : Fin n → ℝ} (tp : 0 < t) (vp : ∀ i, 0 < v i)
    (h j : ℕ) : 0 < profileY h t v j := by
  unfold profileY
  have := vp (-1)
  have := vp ((j:Fin n)-(h:Fin n)-1)
  positivity

lemma profileY_start {t : ℝ} {v : Fin n → ℝ} (tp : 0 < t) (vp : ∀ i, 0 < v i)
    (h : ℕ) : profileY h t v h = 1 := by
  unfold profileY
  rw [sub_self,zero_sub,div_mul_cancel₀ _ (vp _).ne',div_self (pow_pos tp _).ne']

lemma profileY_end {t : ℝ} {v : Fin n → ℝ} (tp : 0 < t) (vp : ∀ i, 0 < v i)
    (h : ℕ) : log (profileY h t v (h+n)) = -(n:ℝ)*log t := by
  have hn : (n:Fin n) = 0 := by apply Fin.ext; simp [Fin.val_natCast]
  unfold profileY
  rw [Nat.cast_add,hn,add_zero,sub_self,zero_sub,div_mul_cancel₀ _ (vp _).ne',
      log_div (pow_pos tp _).ne' (pow_pos tp _).ne',log_pow,log_pow,Nat.cast_add]
  ring

lemma profileY_step {t x : ℝ} {v : Fin n → ℝ} (tp : 0 < t)
    (N : Fin n → ℕ) (h : ℕ) (cap : ∀ i, N i ≤ h)
    (law : ∀ i, x*v i = transfer N t v i) (i : Fin n) :
    let l := h+(i.val+1)
    x*profileY h t v l = window (profileY h t v) l (N i) := by
  let l := h+(i.val+1)
  have hl : (l:Fin n)-(h:Fin n)-1 = i := by
    unfold l
    rw [Nat.cast_add,Nat.cast_add,Fin.cast_val_eq_self,Nat.cast_one]
    abel
  have eq (j : ℕ) (hj : j ∈ range (N i)) :
      profileY h t v (l-(j+1)) = t^h/v (-1)*(t^(j+1)*v (back n j i))/t^l := by
    have le : j+1 ≤ l := by
      have := mem_range.mp hj
      have := cap i
      unfold l
      omega
    have sub : ((l-(j+1):ℕ):Fin n)-(h:Fin n)-1 = back n j i := by
      change _ = i - ((j+1:ℕ):Fin n)
      rw [Nat.cast_sub le,←hl]
      abel
    unfold profileY
    rw [sub,div_eq_div_iff (pow_pos tp _).ne' (pow_pos tp _).ne']
    have pi : t^l = t^(j+1)*t^(l-(j+1)) := by rw [←pow_add,Nat.add_sub_of_le le]
    rw [pi]
    ring
  change x*profileY h t v l = window (profileY h t v) l (N i)
  rw [reverse_window _ _ _ ((cap i).trans (show h ≤ l by unfold l;omega)),sum_congr rfl eq,
    ←sum_div,←mul_sum]
  change x*(t^h/v (-1)*v ((l:Fin n)-(h:Fin n)-1)/t^l) =
    t^h/v (-1)*transfer N t v i/t^l
  rw [hl,←law i]
  ring

def sizes (k : ℕ) (u : Fin n → ℝ) (j : Fin n) := if u j = 0 then k else k+1

/-- The unresolved inequalities are isolated here. The scale t and
    positive vector v are solutions, not free trial parameters. -/
def Tests (x : ℝ) (k : ℕ) : Prop :=
  let q := 1/(1+x)
  let a := (1-q)*q^k
  ∀ (n : ℕ) [NeZero n] (u : Fin n → ℝ), (∀ i, u i = 0 ∨ u i = 1) →
    ∀ t : ℝ, 0 < t → ∀ v : Fin n → ℝ, (∀ i, 0 < v i) →
      (∀ i, x*v i = transfer (sizes k u) t v i) →
      let Y := profileY (k+2) t v
      (∀ j : Fin n, u j = 0 → ∀ m : ℕ, 0 < m → m < k →
        let l := k+2+(j.val+1)
        slope x k*log (window Y l k/window Y l m) ≤ (1-q)*q^m-1.01*a) ∧
      (∀ j : Fin n, u j = 1 →
        let l := k+2+(j.val+1)
        1.03*(a*q) ≤ slope x k*log (1+q*Y (l-(k+2))/window Y l (k+1))) ∧
      dg x k*((∑ i, u i)+a*(1.04-q)*changes (back n) k u)
        ≤ n*(log x - log t - g x k)

theorem tests_binary {x : ℝ} (xp : 0 < x) (kp : 0 < k) (test : Tests x k) :
    BinaryBound x k := by
  intro n inst u bit
  have pos (i : Fin n) : 0 < sizes k u i := by unfold sizes;split <;> omega
  obtain ⟨t,v,tp,vp,e⟩ := periodic_profile (sizes k u) pos x xp
  obtain ⟨sh,lo,b⟩ := test n u bit t tp v vp e
  have cap (i : Fin n) : sizes k u i ≤ k+2 := by unfold sizes;split <;> omega
  refine ⟨profileY (k+2) t v,⟨profileY_pos tp vp _,profileY_start tp vp _,
    profileY_step tp _ _ cap e,sh,lo⟩,?_⟩
  rw [profileY_end tp vp]
  linarith only [b]

theorem from_tests {p x : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (odds : x*(1-p)=p)
    (hk : 4 ≤ k) (lo : (k:ℝ) ≤ x) (hi : x ≤ (k:ℝ)+1) (test : Tests x k) :
    exponent p = AnyWindow.prediction x k := by
  have k4 : (4:ℝ) ≤ k := by exact_mod_cast hk
  exact from_binary hp hp1 odds hk lo hi (tests_binary (by linarith) (by omega) test)

#print axioms periodic_profile
#print axioms from_tests
end SharpT.Frontier.Nine.Ordering.Support
