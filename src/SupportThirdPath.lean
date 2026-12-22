import SupportSecondPath
import SupportLinks
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Route
open Real Grade
open Fifth (Side V state seed applyWord letter Zside Xside A B C W move state_pos state_ge
  state_le limitA low high bnn cnn cba)
def P (s : Side) (j : ℕ) (q : V) :=
  if j=3 then Fifth.P s 3 q else A q + (U s.v-1)*B q + (s.v^2/U s.v)*Fifth.C q

lemma pa (s : Side) (j : ℕ) (q : V) : A q ≤ P s j q := by
  unfold P
  split
  · exact Fifth.pa _ _ _
  linarith only [mul_nonneg (sub_nonneg.mpr (spec s.vp).1.le) (bnn q),
    mul_nonneg (div_nonneg (sq_nonneg s.v) (Upos s.vp).le) (cnn q)]

def cap (s : Side) := Fifth.cap s + U s.v + s.v^2/U s.v

lemma cap_large (s : Side) : Fifth.cap s ≤ cap s := by
  have h := Upos s.vp
  unfold cap
  linarith only [h,div_nonneg (sq_nonneg s.v) h.le]

lemma cap_ge (s : Side) : 1 ≤ cap s := (Fifth.cap_ge s).trans (cap_large s)

lemma pay_cap (s : Side) (j : ℕ) (q : V) : P s j q ≤ cap s * A q := by
  obtain ⟨a,b⟩ := cba q
  have ap := (bnn q).trans b
  unfold P
  split
  · exact (Fifth.pay_cap _ _ _).trans (mul_le_mul_of_nonneg_right (cap_large s) ap)
  unfold cap
  linarith only [bnn q,mul_le_mul_of_nonneg_left b (Upos s.vp).le,
    mul_le_mul_of_nonneg_left (a.trans b) (div_nonneg (sq_nonneg s.v) (Upos s.vp).le),
    mul_le_mul_of_nonneg_right (Fifth.cap_ge s) ap]

lemma pp (s : Side) (j : ℕ) {q : V} (h : 0 < A q) : 0 < P s j q := h.trans_le (pa _ _ _)

def reward (s : Side) (q : V) (m j : ℕ) (r : ℝ) :=
  log (P s j (Fifth.move s j q)) - log (P s (m%5) q) - log r

def costA (s : Word) (v : Side) (r : ℝ) (n : ℕ) :=
  log (P v (code (vertex s n)%5) (state s v n)) - n*log r
lemma inc (s : Word) (v : Side) (r : ℝ) (i : ℕ) :
    costA s v r (i+1) - costA s v r i =
    reward v (state s v i) (code (vertex s i)) (letter s i) r := by
  rw [costA,costA,state,vertex,last,reward]
  push_cast; ring

def expense (s : Word) (z x : Side) (a b t : ℝ) (n : ℕ) :=
  costA s z a n - t*costA s x b n

variable {z x : Side} {a b t : ℝ}
def Local (z x : Side) (a b t : ℝ) (F : H → ℝ) : Prop :=
  ∀ (q : H) {j : ℕ} (hj : j < 5) (zq xq : V),
    0 < A (applyWord z (depth q) (code q) zq) →
    0 < A (applyWord x (depth q) (code q) xq) →
    reward z (applyWord z (depth q) (code q) zq) (code q) j a -
    t*reward x (applyWord x (depth q) (code q) xq) (code q) j b ≤
      F (target q j hj)-F q

lemma walkRoute (F : H → ℝ) (u : Local z x a b t F)
    (s : Word) {i : ℕ} (age : 12 ≤ i) :
    expense s z x a b t (i+1) - F (vertex s (i+1)) ≤
    expense s z x a b t i - F (vertex s i) := by
  obtain ⟨r,e⟩ := history s z age
  obtain ⟨w,d⟩ := history s x age
  have m := u (vertex s i) (lett s i) r w
    (by rw [← e]; exact state_pos _ _ _) (by rw [← d]; exact state_pos _ _ _)
  rw [← e,← d,← inc,← inc] at m
  unfold expense
  rw [vertex]
  linarith only [m]

theorem boundedRoute (F : H → ℝ) (u : Local z x a b t F)
    (tp : 0 ≤ t) (zw : z.w=z.v) (xw : x.w=0) :
    ∃ K : ℝ, ∀ (s : Word) (n : ℕ), Live s n →
    log (Z s z.v n)-n*log a - t*(log (Z s x.v n)-n*log b) ≤ K := by
  obtain ⟨M,m⟩ := (Set.finite_range (fun q => |F q|)).bddAbove
  have k (q : H) : -M ≤ F q ∧ F q ≤ M := abs_le.mp (m (Set.mem_range_self q))
  let initial := fun n : ℕ => log (cap z*limitA z^n)-n*log a+t*(n*log b)
  obtain ⟨L,l⟩ := ((Set.finite_Iic (12:ℕ)).image initial).bddAbove
  refine ⟨L+M+M+t*log (cap x),?_⟩
  intro s n live
  have bound (i : ℕ) : expense s z x a b t i - F (vertex s i) ≤ L+M := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i ≤ 12
      · have d : initial i ≤ L := l (Set.mem_image_of_mem initial hi)
        have sm := log_le_log (pp z (code (vertex s i)%5) (state_pos s z i))
          ((pay_cap _ _ _).trans (mul_le_mul_of_nonneg_left (state_le s z i) (zero_le_one.trans (cap_ge z))))
        have bg := log_nonneg ((state_ge s x i).trans (pa x (code (vertex s i)%5) _))
        dsimp only [initial] at d
        unfold expense costA
        linarith only [d,sm,mul_nonneg tp bg,(k (vertex s i)).1]
      cases i with
      | zero => omega
      | succ i => exact (walkRoute F u s (i:=i) (by omega)).trans (ih i (by omega))
  have sm := log_le_log (Z_pos live z.vp.le) ((high live zw).1.trans (pa z (code (vertex s n)%5) _))
  have cp := zero_lt_one.trans_le (cap_ge x)
  have bg := log_le_log (pp x (code (vertex s n)%5) (state_pos s x n))
    ((pay_cap _ _ _).trans (mul_le_mul_of_nonneg_left (low live xw).1 cp.le))
  rw [log_mul cp.ne' (Z_pos live x.vp.le).ne'] at bg
  have j := bound n
  unfold expense costA at j
  linarith only [j,sm,mul_le_mul_of_nonneg_left bg tp,(k (vertex s n)).2]

theorem fixedRoute {v : ℝ} (vp : 1 < v) (F : H → ℝ)
    (h : Local (Zside vp) (Xside vp) (AnyWindow.L v⁻¹ 3) (AnyWindow.L v 3)
      (Ordering.slope v 3) F) :
    Bridge.Fixed v (log (AnyWindow.L v⁻¹ 3)) (log (AnyWindow.L v 3)) (Ordering.slope v 3) := by
  have xp := zero_lt_one.trans vp
  have tp : 0 ≤ Ordering.slope v 3 := (div_pos
    (sub_pos.mpr (log_lt_log (AnyWindow.lp (inv_pos.mpr xp) (by decide : 0<3))
      (AnyWindow.grow (inv_pos.mpr xp) (by decide : 0<3))))
    (sub_pos.mpr (log_lt_log (AnyWindow.lp xp (by decide : 0<3))
      (AnyWindow.grow xp (by decide : 0<3))))).le
  obtain ⟨K,bound⟩ := boundedRoute F h tp rfl rfl
  exact Bridge.fromBound xp (K:=K) bound

end SharpT.Frontier.Nine.Ordering.Support.Route
