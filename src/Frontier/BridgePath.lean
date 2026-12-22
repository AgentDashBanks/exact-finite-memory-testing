import Frontier.BridgePay
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

open Packed
def cap (s : Side) := 1 + U s.v + extra3 s + R s.v
lemma cap_ge (s : Side) : 1 ≤ cap s := by
  have p := R_pos s.vp
  have u := Upos s.vp
  have d := div_nonneg (sq_nonneg s.v) u.le
  unfold cap extra3; linarith
lemma pay_cap (s : Side) (j : ℕ) (q : V) : P s j q ≤ cap s * A q := by
  obtain ⟨a,b⟩ := cba q
  have z := mul_nonneg (div_nonneg (sq_nonneg s.v) (Upos s.vp).le) (ann q)
  have r := mul_nonneg (R_pos s.vp).le (ann q)
  have u := mul_nonneg (Upos s.vp).le (ann q)
  unfold cap P extra3
  split
  · linarith only [r,bnn q,mul_le_mul_of_nonneg_left b (Upos s.vp).le,
      mul_le_mul_of_nonneg_left (a.trans b) (div_nonneg (sq_nonneg s.v) (Upos s.vp).le)]
  linarith only [z,u,bnn q,mul_le_mul_of_nonneg_left b (R_pos s.vp).le]

lemma state_ge (s : Word) (v : Side) (n : ℕ) : 1 ≤ A (state s v n) := by
  induction n with
  | zero => norm_num [A,B,C,state,seed]
  | succ n ih =>
    rw [state,ma]; exact ih.trans (le_add_of_nonneg_left (move v (letter s n) (state s v n)).ha)

def limitA (v : Side) := 1+v.v+v.v^2+extra v
lemma limit_pos (v : Side) : 1 ≤ limitA v := by
  have := v.vp
  have e := div_nonneg (pow_nonneg v.vp.le 3) (sub_nonneg.mpr v.wl.le)
  unfold limitA extra; nlinarith
lemma state_le (s : Word) (v : Side) (n : ℕ) : A (state s v n) ≤ limitA v^n := by
  induction n with
  | zero => norm_num [A,B,C,state,seed]
  | succ n ih =>
    rw [state,ma,pow_succ' (limitA v) n]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (limit_pos v)))
    set q := state s v n
    obtain ⟨a,b⟩ := cba q
    have d := (show q.d ≤ C q from le_add_of_nonneg_left q.hc).trans (a.trans b)
    have u {j k : ℕ} {x y : ℝ} (p : 0 ≤ x) (e : x ≤ A q) (l : 0 ≤ y) :
        (if k ≤ j then y else 0)*x ≤ y*A q :=
      mul_le_mul (by split; exact le_rfl; exact l) e p l
    unfold digit limitA
    let j := letter s n
    linarith only [u (j:=j) (k:=1) (bnn q) b v.vp.le,u (j:=j) (k:=2) (cnn q) (a.trans b)
      (sq_nonneg v.v), u (j:=j) (k:=3) q.hd d (show 0 ≤ extra v from
        div_nonneg (pow_nonneg v.vp.le _) (sub_nonneg.mpr v.wl.le))]

def costA (s : Word) (v : Side) (r : ℝ) (n : ℕ) :=
  log (P v (code (vertex s n)%4) (state s v n)) - n*log r
lemma inc (s : Word) (v : Side) (r : ℝ) (i : ℕ) :
    costA s v r (i+1) - costA s v r i =
    reward v (state s v i) (code (vertex s i)) (letter s i) r := by
  rw [costA,costA,state,vertex,last,reward]
  push_cast; ring

variable {cfg : Config} {f g h lo hi : ℕ} {z x : Side} {a b t : ℝ}
def expense (s : Word) (z x : Side) (a b t : ℝ) (n : ℕ) :=
  costA s z a n - t*costA s x b n

lemma walk (p : Params cfg z x a b t lo hi) (u : Ledger cfg f g h lo hi)
    (s : Word) {i : ℕ} (age : 10 ≤ i) :
    expense s z x a b t (i+1) - money h (vertex s (i+1)) ≤
    expense s z x a b t i - money h (vertex s i) := by
  obtain ⟨r,e⟩ := history s z age
  obtain ⟨w,d⟩ := history s x age
  have m := local_step p u (vertex s i) (lett s i) r w
    (by rw [← e]; exact state_pos _ _ _) (by rw [← d]; exact state_pos _ _ _)
  rw [← e,← d,← inc,← inc] at m
  unfold expense
  rw [vertex]
  linarith only [m]

theorem bounded (p : Params cfg z x a b t lo hi) (u : Ledger cfg f g h lo hi)
    (zw : z.w=z.v) (xw : x.w=0) :
    ∃ K : ℝ, ∀ (s : Word) (n : ℕ), Live s n →
    log (Z s z.v n)-n*log a - t*(log (Z s x.v n)-n*log b) ≤ K := by
  have tp := (valpos _).trans p.left
  obtain ⟨M,m⟩ := (Set.finite_range (fun q => |money h q|)).bddAbove
  have k (q : H) : -M ≤ money h q ∧ money h q ≤ M := abs_le.mp (m (Set.mem_range_self q))
  let initial := fun n : ℕ => log (cap z*limitA z^n)-n*log a+t*(n*log b)
  obtain ⟨L,l⟩ := ((Set.finite_Iic (10:ℕ)).image initial).bddAbove
  refine ⟨L+M+M+t*log (cap x),?_⟩
  intro s n live
  have bound (i : ℕ) : expense s z x a b t i - money h (vertex s i) ≤ L+M := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i ≤ 10
      · have d : initial i ≤ L := l (Set.mem_image_of_mem initial hi)
        have sm := log_le_log (pp z (code (vertex s i)%4) (state_pos s z i))
          ((pay_cap _ _ _).trans (mul_le_mul_of_nonneg_left (state_le s z i) (zero_le_one.trans (cap_ge z))))
        have bg := log_nonneg ((state_ge s x i).trans (pa x (code (vertex s i)%4) _))
        dsimp only [initial] at d
        unfold expense costA
        linarith only [d,sm,mul_nonneg tp bg,(k (vertex s i)).1]
      cases i with
      | zero => omega
      | succ i => exact (walk p u s (i:=i) (by omega)).trans (ih i (by omega))
  have sm := log_le_log (Z_pos live z.vp.le) ((high live zw).1.trans (pa z (code (vertex s n)%4) _))
  have cp := zero_lt_one.trans_le (cap_ge x)
  have bg := log_le_log (pp x (code (vertex s n)%4) (state_pos s x n))
    ((pay_cap _ _ _).trans (mul_le_mul_of_nonneg_left (low live xw).1 cp.le))
  rw [log_mul cp.ne' (Z_pos live x.vp.le).ne'] at bg
  have j := bound n
  unfold expense costA at j
  linarith only [j,sm,mul_le_mul_of_nonneg_left bg tp,(k (vertex s n)).2]

end SharpT.Frontier.Nine.Bridge
