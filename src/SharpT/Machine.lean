import SharpT.Mctt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The machine bound (paper, Theorem `thm:treegap` Steps 1-2 with `eq:treeBsharp`,
    Corollary `cor:Tsharp`, Proposition `prop:logfree`, Theorem `thm:Esecond`'s
    finite-`N` bound). A deterministic machine is a two-label graph: input 1 follows `a`
    (label A), input 0 follows `b` (label B). Under truth 1, input 1 has probability `p`. -/
noncomputable section
namespace SharpT
open Finset Real

namespace Graph
variable {G : Graph}

/-- Every state reaches every state. -/
def Irred (G : Graph) : Prop := G.V.Nonempty ∧ ∀ u ∈ G.V, ∀ v ∈ G.V, G.Conn u v

/-- `π` is a stationary measure when label A has probability `α` and label B `β`. -/
def Stat (G : Graph) (α β : ℝ) (π : ℕ → ℝ) : Prop :=
  ∀ x ∈ G.V, ∑ y ∈ G.V, ∑ c : Bool, (if G.lbl c y = x then π y * pc α β c else 0) = π x

/-- Stationary laws under truth 1 and truth 0, from the tree theorem. -/
def pi1 (G : Graph) (p : ℝ) (x : ℕ) : ℝ := G.tw p (1-p) x / ∑ y ∈ G.V, G.tw p (1-p) y
def pi0 (G : Graph) (p : ℝ) (x : ℕ) : ℝ := G.tw (1-p) p x / ∑ y ∈ G.V, G.tw (1-p) p y

/-- Bayes error of the best readout. -/
def Pe (G : Graph) (p : ℝ) : ℝ := (1/2) * ∑ x ∈ G.V, min (G.pi0 p x) (G.pi1 p x)

lemma tw_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℕ} (hT : (G.trees x).Nonempty) :
    0 < G.tw α β x :=
  sum_pos (fun S _ => prod_pos fun v _ => by split_ifs <;> assumption) hT

lemma stat_norm {α β : ℝ} (hαβ : α + β = 1) :
    G.Stat α β (fun x => G.tw α β x / ∑ y ∈ G.V, G.tw α β y) := by
  intro x hx
  set Z := ∑ y ∈ G.V, G.tw α β y
  have e : ∀ y c, (if G.lbl c y = x then G.tw α β y / Z * pc α β c else 0) =
      (if G.lbl c y = x then G.tw α β y * pc α β c else 0) * Z⁻¹ := by
    intro y c
    split_ifs
    · rw [div_eq_mul_inv]; ring
    · simp
  simp only [e, ← sum_mul]
  rw [mctt hαβ hx, div_eq_mul_inv]

lemma wt_eq {α β : ℝ} (hα : 0 < α) {U S : Finset ℕ} (hS : S ⊆ U) :
    wt α β U S = α ^ U.card * (β / α) ^ S.card := by
  classical
  unfold wt
  have e : ∀ v ∈ U, (if v ∈ S then β else α) = α * (if v ∈ S then β / α else 1) := by
    intro v _
    split_ifs
    · field_simp
    · ring
  rw [prod_congr rfl e, prod_mul_distrib, prod_const, prod_ite_mem, inter_eq_right.mpr hS,
    prod_const]

lemma tw_eq {p q : ℝ} (hp : 0 < p) {x : ℕ} (hx : x ∈ G.V) :
    G.tw p q x = p ^ (G.V.card - 1) * G.Pw x (q / p) := by
  unfold tw Pw
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [wt_eq hp (mem_trees.mp hS).1, card_erase_of_mem hx]

lemma pi1_eq {p : ℝ} (hp : 0 < p) {x : ℕ} (hx : x ∈ G.V) :
    G.pi1 p x = G.Pw x ((1-p)/p) / ∑ y ∈ G.V, G.Pw y ((1-p)/p) := by
  unfold pi1
  rw [tw_eq hp hx, sum_congr rfl (fun y hy => tw_eq (q := 1-p) hp hy), ← mul_sum,
    mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]

lemma pi0_eq {p : ℝ} (hp : 0 < p) {x : ℕ} (hx : x ∈ G.V) :
    G.pi0 p x = G.swap.Pw x ((1-p)/p) / ∑ y ∈ G.V, G.swap.Pw y ((1-p)/p) := by
  unfold pi0
  simp only [tw_swap (G := G) (α := p) (β := 1-p)]
  have ex : G.swap.tw p (1-p) x = p ^ (G.V.card - 1) * G.swap.Pw x ((1-p)/p) :=
    tw_eq (G := G.swap) hp hx
  have es : ∑ y ∈ G.V, G.swap.tw p (1-p) y =
      ∑ y ∈ G.V, p ^ (G.V.card - 1) * G.swap.Pw y ((1-p)/p) :=
    sum_congr rfl (fun y hy => tw_eq (G := G.swap) hp hy)
  rw [ex, es, ← mul_sum, mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')]

/-! ### Convexity, Cauchy-Schwarz -/

lemma jensen_exp {ι : Type*} (s : Finset ι) (a X : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hP : 0 < ∑ i ∈ s, a i) :
    (∑ i ∈ s, a i) * exp ((∑ i ∈ s, a i * X i) / ∑ i ∈ s, a i) ≤ ∑ i ∈ s, a i * exp (X i) := by
  set P := ∑ i ∈ s, a i
  set m := (∑ i ∈ s, a i * X i) / P
  have key : ∀ i ∈ s, exp m * a i + exp m * (a i * X i) - exp m * m * a i ≤
      a i * exp (X i) := by
    intro i hi
    have h1 : 1 + (X i - m) ≤ exp (X i - m) := by linarith [add_one_le_exp (X i - m)]
    have h2 : exp (X i) = exp m * exp (X i - m) := by rw [← exp_add]; ring_nf
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (ha i hi) (exp_pos m).le)
    nlinarith [this]
  have hs : ∑ i ∈ s, (exp m * a i + exp m * (a i * X i) - exp m * m * a i) = P * exp m := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have hmP : m * P = ∑ i ∈ s, a i * X i := div_mul_cancel₀ _ hP.ne'
    rw [mul_assoc (exp m) m P, hmP]
    ring
  linarith [sum_le_sum key]

lemma wpow (δ : ℝ) (k : ℕ) : exp (-δ) ^ k = exp (-δ * k) := by
  rw [← exp_nat_mul]; ring_nf

/-- Step 1 (convexity of `ln T(e^θ)`), with `R` the tree sum at the opposite tilt. -/
lemma tree_jensen (H : Graph) {x : ℕ} (hT : (H.trees x).Nonempty) (δ : ℝ) :
    log (H.Pw x (exp (-δ))) -
      log (∑ S ∈ H.trees x, exp (-δ) ^ ((H.V.erase x).card - S.card)) ≤
      δ * ((H.V.erase x).card - 2 * (H.Qw x (exp (-δ)) / H.Pw x (exp (-δ)))) := by
  set n := (H.V.erase x).card
  set w := exp (-δ)
  have hw : 0 < w := exp_pos _
  have hle : ∀ S ∈ H.trees x, S.card ≤ n := fun S hS => card_le_card (mem_trees.mp hS).1
  have hP : 0 < H.Pw x w := sum_pos (fun S _ => pow_pos hw _) hT
  have J := jensen_exp (H.trees x) (fun S => w ^ S.card) (fun S => -δ * (n - 2 * S.card))
    (fun S _ => (pow_pos hw _).le) hP
  have eR : ∑ S ∈ H.trees x, w ^ S.card * exp (-δ * (n - 2 * S.card)) =
      ∑ S ∈ H.trees x, w ^ (n - S.card) := by
    apply sum_congr rfl
    intro S hS
    rw [wpow, wpow, ← exp_add, Nat.cast_sub (hle S hS)]
    ring_nf
  have eX : ∑ S ∈ H.trees x, w ^ S.card * (-δ * (n - 2 * S.card)) =
      -δ * (n * H.Pw x w - 2 * H.Qw x w) := by
    unfold Pw Qw
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro S _
    ring
  have hR : 0 < ∑ S ∈ H.trees x, w ^ (n - S.card) := sum_pos (fun S _ => pow_pos hw _) hT
  simp only at J
  rw [eR, eX] at J
  change H.Pw x w * exp (-δ * (n * H.Pw x w - 2 * H.Qw x w) / H.Pw x w) ≤ _ at J
  have l := log_le_log (mul_pos hP (exp_pos _)) J
  rw [log_mul hP.ne' (exp_pos _).ne', log_exp] at l
  have e2 : -δ * (n * H.Pw x w - 2 * H.Qw x w) / H.Pw x w =
      -(δ * (n - 2 * (H.Qw x w / H.Pw x w))) := by field_simp
  rw [e2] at l
  linarith

/-- Step 2 (convexity at `0`): `T(e^δ) T(e^{-δ}) ≥ T(1)^2`, via Cauchy-Schwarz. -/
lemma tree_cs (H : Graph) (x : ℕ) (δ : ℝ) :
    ((H.trees x).card : ℝ) ^ 2 * exp (-δ * (H.V.erase x).card) ≤
      H.Pw x (exp (-δ)) * ∑ S ∈ H.trees x, exp (-δ) ^ ((H.V.erase x).card - S.card) := by
  set n := (H.V.erase x).card
  have hle : ∀ S ∈ H.trees x, S.card ≤ n := fun S hS => card_le_card (mem_trees.mp hS).1
  have cs := sum_mul_sq_le_sq_mul_sq (H.trees x) (fun S => exp (-δ * S.card / 2))
    (fun S => exp (-δ * (n - S.card) / 2))
  have e1 : ∑ S ∈ H.trees x, exp (-δ * S.card / 2) * exp (-δ * (n - S.card) / 2) =
      (H.trees x).card * exp (-δ * n / 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro S _
    rw [← exp_add]
    ring_nf
  have hsq : ∀ z : ℝ, exp (z / 2) ^ 2 = exp z := fun z => by rw [pow_two, ← exp_add]; ring_nf
  have e2 : ∑ S ∈ H.trees x, exp (-δ * S.card / 2) ^ 2 = H.Pw x (exp (-δ)) := by
    unfold Pw
    apply sum_congr rfl
    intro S _
    rw [hsq, wpow]
  have e3 : ∑ S ∈ H.trees x, exp (-δ * (n - S.card) / 2) ^ 2 =
      ∑ S ∈ H.trees x, exp (-δ) ^ (n - S.card) := by
    apply sum_congr rfl
    intro S hS
    rw [hsq, wpow, Nat.cast_sub (hle S hS)]
  rw [e1, e2, e3, mul_pow, hsq] at cs
  exact cs

/-! ### The cut argument (Step 2: an undecided state) -/

lemma flow (hst : G.Stat α β π) (hαβ : α + β = 1) {L : Finset ℕ} (hL : L ⊆ G.V) :
    ∑ y ∈ L, ∑ c : Bool, (if G.lbl c y ∈ L then 0 else π y * pc α β c) =
      ∑ y ∈ G.V \ L, ∑ c : Bool, (if G.lbl c y ∈ L then π y * pc α β c else 0) := by
  classical
  have h1 : ∑ x ∈ L, π x =
      ∑ y ∈ G.V, ∑ c : Bool, (if G.lbl c y ∈ L then π y * pc α β c else 0) := by
    calc ∑ x ∈ L, π x = ∑ x ∈ L, ∑ y ∈ G.V, ∑ c : Bool,
          (if G.lbl c y = x then π y * pc α β c else 0) :=
          sum_congr rfl (fun x hx => (hst x (hL hx)).symm)
      _ = ∑ y ∈ G.V, ∑ c : Bool, ∑ x ∈ L,
          (if G.lbl c y = x then π y * pc α β c else 0) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro y _
          rw [sum_comm]
      _ = _ := by
          apply sum_congr rfl
          intro y _
          apply sum_congr rfl
          intro c _
          rw [sum_ite_eq]
  have h2 : ∑ x ∈ L, π x = ∑ y ∈ L, ∑ c : Bool,
      ((if G.lbl c y ∈ L then π y * pc α β c else 0) +
        (if G.lbl c y ∈ L then 0 else π y * pc α β c)) := by
    apply sum_congr rfl
    intro y _
    have : ∀ c : Bool, ((if G.lbl c y ∈ L then π y * pc α β c else 0) +
        (if G.lbl c y ∈ L then 0 else π y * pc α β c)) = π y * pc α β c := by
      intro c; split_ifs <;> simp
    rw [sum_congr rfl (fun c _ => this c), ← mul_sum]
    simp only [Fintype.sum_bool, pc, if_true, Bool.false_eq_true, if_false]
    rw [add_comm β α, hαβ, mul_one]
  rw [← sum_sdiff hL] at h1
  simp only [sum_add_distrib] at h2
  linarith

lemma exit_edge {L : Finset ℕ} {u v : ℕ} (h : G.Conn u v) (hu : u ∈ L) (hv : v ∉ L) :
    ∃ y ∈ L, ∃ c, G.lbl c y ∉ L := by
  classical
  obtain ⟨n, x, h0, hn, hw⟩ := h
  have ex : ∃ j, x j ∉ L := ⟨n, by rw [hn]; exact hv⟩
  have hj := Nat.find_spec ex
  have hj0 : Nat.find ex ≠ 0 := by
    intro e
    rw [e, h0] at hj
    exact hj hu
  have hjn : Nat.find ex ≤ n := Nat.find_min' ex (by rw [hn]; exact hv)
  have hprev : x (Nat.find ex - 1) ∈ L :=
    Classical.byContradiction fun hc => Nat.find_min ex (by omega) hc
  refine ⟨_, hprev, ?_⟩
  have e1 : Nat.find ex - 1 + 1 = Nat.find ex := by omega
  rcases hw (Nat.find ex - 1) (by omega) with e | e
  · refine ⟨false, ?_⟩
    simp only [lbl, Bool.false_eq_true, if_false]
    rw [← e, e1]
    exact hj
  · refine ⟨true, ?_⟩
    simp only [lbl, if_true]
    rw [← e, e1]
    exact hj

lemma pc_ratio {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (c : Bool) :
    0 < pc (1-p) p c ∧ pc p (1-p) c ≤ p / (1-p) * pc (1-p) p c ∧
      pc (1-p) p c / (p / (1-p)) ≤ pc p (1-p) c := by
  have hq : 0 < 1 - p := by linarith
  cases c
  · simp only [pc, Bool.false_eq_true, if_false]
    refine ⟨hq, by field_simp, ?_⟩
    rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  · simp only [pc, if_true]
    refine ⟨by linarith, ?_, by field_simp⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    nlinarith

/-- Some state has `|ln ℓ| ≤ δ`. -/
lemma cut (hirr : G.Irred) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {π0 π1 : ℕ → ℝ}
    (h0 : ∀ x ∈ G.V, 0 < π0 x) (h1 : ∀ x ∈ G.V, 0 < π1 x)
    (s0 : ∑ x ∈ G.V, π0 x = 1) (s1 : ∑ x ∈ G.V, π1 x = 1)
    (st0 : G.Stat (1-p) p π0) (st1 : G.Stat p (1-p) π1) :
    ∃ m ∈ G.V, |log (π1 m) - log (π0 m)| ≤ log (p / (1-p)) := by
  classical
  have hq : 0 < 1 - p := by linarith
  set r := p / (1-p) with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hq]; linarith
  have hr0 : 0 < r := by linarith
  by_contra hne
  push_neg at hne
  set L := G.V.filter (fun y => π1 y < π0 y)
  have inL : ∀ y ∈ L, π1 y * r < π0 y := by
    intro y hy
    obtain ⟨hyV, hlt⟩ := mem_filter.mp hy
    have hl : log (π1 y) < log (π0 y) := log_lt_log (h1 y hyV) hlt
    have := hne y hyV
    rw [abs_of_neg (by linarith)] at this
    have : log (π1 y * r) < log (π0 y) := by
      rw [log_mul (h1 y hyV).ne' hr0.ne']; linarith
    exact (log_lt_log_iff (mul_pos (h1 y hyV) hr0) (h0 y hyV)).mp this
  have outL : ∀ y ∈ G.V \ L, r * π0 y < π1 y := by
    intro y hy
    obtain ⟨hyV, hyL⟩ := mem_sdiff.mp hy
    have hge : π0 y ≤ π1 y := by
      by_contra hc
      exact hyL (mem_filter.mpr ⟨hyV, lt_of_not_le hc⟩)
    have hl : log (π0 y) ≤ log (π1 y) := log_le_log (h0 y hyV) hge
    have := hne y hyV
    rw [abs_of_nonneg (by linarith)] at this
    have : log (r * π0 y) < log (π1 y) := by
      rw [log_mul hr0.ne' (h0 y hyV).ne']; linarith
    exact (log_lt_log_iff (mul_pos hr0 (h0 y hyV)) (h1 y hyV)).mp this
  have hLsub : L ⊆ G.V := filter_subset _ _
  have hLne : L.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have : ∑ x ∈ G.V, π0 x < ∑ x ∈ G.V, π1 x := by
      apply sum_lt_sum_of_nonempty hirr.1
      intro y hy
      have hyL : y ∈ G.V \ L := by rw [hc, sdiff_empty]; exact hy
      have := outL y hyL
      nlinarith [h0 y hy]
    linarith
  have hout : (G.V \ L).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hc
    have : ∑ x ∈ G.V, π1 x < ∑ x ∈ G.V, π0 x := by
      apply sum_lt_sum_of_nonempty hirr.1
      intro y hy
      have := inL y (hc hy)
      nlinarith [h1 y hy]
    linarith
  obtain ⟨u, hu⟩ := hLne
  obtain ⟨v, hv⟩ := hout
  obtain ⟨y0, hy0, c0, hc0⟩ := exit_edge (hirr.2 u (hLsub hu) v (mem_sdiff.mp hv).1) hu
    (mem_sdiff.mp hv).2
  have b1 := flow st1 (by ring) hLsub
  have b0 := flow st0 (by ring) hLsub
  have ltout : ∑ y ∈ L, ∑ c : Bool, (if G.lbl c y ∈ L then 0 else π1 y * pc p (1-p) c) <
      ∑ y ∈ L, ∑ c : Bool, (if G.lbl c y ∈ L then 0 else π0 y * pc (1-p) p c) := by
    have term : ∀ y ∈ L, ∀ c, π1 y * pc p (1-p) c < π0 y * pc (1-p) p c := by
      intro y hy c
      obtain ⟨hpos, hle, -⟩ := pc_ratio hp hp1 c
      have hyV := hLsub hy
      calc π1 y * pc p (1-p) c ≤ π1 y * (r * pc (1-p) p c) :=
            mul_le_mul_of_nonneg_left hle (h1 y hyV).le
        _ = (π1 y * r) * pc (1-p) p c := by ring
        _ < π0 y * pc (1-p) p c := mul_lt_mul_of_pos_right (inL y hy) hpos
    apply sum_lt_sum
    · intro y hy
      apply sum_le_sum
      intro c _
      split_ifs
      · exact le_rfl
      · exact (term y hy c).le
    · refine ⟨y0, hy0, ?_⟩
      apply sum_lt_sum
      · intro c _
        split_ifs
        · exact le_rfl
        · exact (term y0 hy0 c).le
      · exact ⟨c0, mem_univ _, by rw [if_neg hc0, if_neg hc0]; exact term y0 hy0 c0⟩
  have gein : ∑ y ∈ G.V \ L, ∑ c : Bool, (if G.lbl c y ∈ L then π0 y * pc (1-p) p c else 0) ≤
      ∑ y ∈ G.V \ L, ∑ c : Bool, (if G.lbl c y ∈ L then π1 y * pc p (1-p) c else 0) := by
    apply sum_le_sum
    intro y hy
    apply sum_le_sum
    intro c _
    split_ifs
    · obtain ⟨hpos, -, hge⟩ := pc_ratio hp hp1 c
      have hyV := (mem_sdiff.mp hy).1
      calc π0 y * pc (1-p) p c = (r * π0 y) * (pc (1-p) p c / r) := by field_simp; ring
        _ ≤ π1 y * pc p (1-p) c :=
            mul_le_mul (outL y hy).le hge (div_pos hpos hr0).le (h1 y hyV).le
    · exact le_rfl
  linarith

/-! ### Assembly -/

lemma final_alg {y L δ n Cs D : ℝ} (hδ : 0 < δ) (hCs : 0 ≤ Cs) (hn : 0 ≤ n) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (h1 : 2 * y - 2 * L ≤ 2 * δ * n - 2 * δ * D)
    (h2 : 2 * y ≤ 2 * L + δ * n + Cs * D + δ) :
    y ≤ δ * (Cs + δ) / ((Cs + δ) + δ) * n + 2 * L + δ := by
  have hpos : 0 < Cs + δ + δ := by linarith
  have h1' : δ * D ≤ δ * n - y + L := by linarith
  have a := mul_le_mul_of_nonneg_left h2 hδ.le
  have b := mul_le_mul_of_nonneg_left h1' hCs
  have e : δ * (Cs + δ) / (Cs + δ + δ) * n = δ * (Cs + δ) * n / (Cs + δ + δ) := by ring
  rw [e]
  have : y - 2 * L - δ ≤ δ * (Cs + δ) * n / (Cs + δ + δ) := by
    rw [le_div_iff₀ hpos]
    nlinarith [mul_nonneg hL hCs, mul_nonneg hL hδ.le, mul_nonneg hδ.le hCs]
  linarith

lemma log_tbound {P T Q : ℝ} (hP : 0 < P) (h : P * log P ≤ P * log T + C * Q) :
    log P ≤ log T + C * (Q / P) := by
  have e : C * (Q / P) = (C * Q) / P := by ring
  rw [e, ← sub_le_iff_le_add', le_div_iff₀ hP]
  linarith

/-- **Machine bound** (Theorem `thm:Esecond`, finite `N`): every irreducible machine
    satisfies `-ln P_e ≤ δ C/(C+δ) (N-1) + 2 ln(2N) + δ` with `C = C* + δ`. -/
theorem stationary_bound (hirr : G.Irred) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    -log (G.Pe p) ≤ log (p/(1-p)) * (C + log (p/(1-p))) /
        ((C + log (p/(1-p))) + log (p/(1-p))) * (G.V.card - 1) +
      2 * log (2 * G.V.card) + log (p/(1-p)) := by
  classical
  have hq : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  set δ := log (p/(1-p)) with hδdef
  have hδ : 0 < δ := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have hw : (1-p)/p = exp (-δ) := by
    rw [hδdef, exp_neg, exp_log (div_pos hp0 hq), inv_div]
  set w := exp (-δ)
  set N := G.V.card
  have hVne := hirr.1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast card_pos.mpr hVne
  set n := N - 1
  have hn : ∀ x ∈ G.V, (G.V.erase x).card = n := fun x hx => card_erase_of_mem hx
  have hnR : ((n : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by exact_mod_cast hN1)]; simp
  -- trees everywhere
  have hT : ∀ x ∈ G.V, (G.trees x).Nonempty := fun x hx =>
    tree_exists hx (fun u hu => hirr.2 u hu x hx)
  have hTs : ∀ x ∈ G.V, (G.swap.trees x).Nonempty := fun x hx => by
    rw [swap_trees]; exact (hT x hx).image _
  set A : ℕ → ℝ := fun x => G.Pw x w
  set B : ℕ → ℝ := fun x => G.swap.Pw x w
  have hA : ∀ x ∈ G.V, 0 < A x := fun x hx => sum_pos (fun S _ => pow_pos (exp_pos _) _) (hT x hx)
  have hB : ∀ x ∈ G.V, 0 < B x := fun x hx =>
    sum_pos (fun S _ => pow_pos (exp_pos _) _) (hTs x hx)
  set ZA := ∑ y ∈ G.V, A y
  set ZB := ∑ y ∈ G.V, B y
  have e1 : ∀ x ∈ G.V, G.pi1 p x = A x / ZA := fun x hx => by rw [pi1_eq hp0 hx, hw]
  have e0 : ∀ x ∈ G.V, G.pi0 p x = B x / ZB := fun x hx => by rw [pi0_eq hp0 hx, hw]
  have hZA : 0 < ZA := sum_pos hA hVne
  have hZB : 0 < ZB := sum_pos hB hVne
  -- extreme states
  obtain ⟨t, ht, htmax⟩ := exists_max_image G.V A hVne
  obtain ⟨b, hb, hbmax⟩ := exists_max_image G.V B hVne
  have ZAle : ZA ≤ N * A t := by
    have := sum_le_card_nsmul G.V A (A t) htmax
    rw [nsmul_eq_mul] at this; exact this
  have ZBle : ZB ≤ N * B b := by
    have := sum_le_card_nsmul G.V B (B b) hbmax
    rw [nsmul_eq_mul] at this; exact this
  -- the undecided state
  have hpi1 : ∀ x ∈ G.V, 0 < G.pi1 p x := fun x hx => by rw [e1 x hx]; exact div_pos (hA x hx) hZA
  have hpi0 : ∀ x ∈ G.V, 0 < G.pi0 p x := fun x hx => by rw [e0 x hx]; exact div_pos (hB x hx) hZB
  have s1 : ∑ x ∈ G.V, G.pi1 p x = 1 := by
    rw [sum_congr rfl e1]; simp_rw [div_eq_mul_inv]; rw [← sum_mul]; exact mul_inv_cancel₀ hZA.ne'
  have s0 : ∑ x ∈ G.V, G.pi0 p x = 1 := by
    rw [sum_congr rfl e0]; simp_rw [div_eq_mul_inv]; rw [← sum_mul]; exact mul_inv_cancel₀ hZB.ne'
  have st1 : G.Stat p (1-p) (G.pi1 p) := stat_norm (by ring)
  have st0 : G.Stat (1-p) p (G.pi0 p) := stat_norm (by ring)
  obtain ⟨m, hm, hcut⟩ := cut hirr hp hp1 hpi0 hpi1 s0 s1 st0 st1
  -- Bayes error
  have hPe : ∀ x ∈ G.V, (1/2) * min (G.pi0 p x) (G.pi1 p x) ≤ G.Pe p := fun x hx => by
    unfold Pe
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact single_le_sum (f := fun x => min (G.pi0 p x) (G.pi1 p x))
      (fun y hy => le_min (hpi0 y hy).le (hpi1 y hy).le) hx
  have hPe0 : 0 < G.Pe p := lt_of_lt_of_le
    (mul_pos (by norm_num) (lt_min (hpi0 t ht) (hpi1 t ht))) (hPe t ht)
  set y := -log (G.Pe p) with hydef
  set Ld := log (2 * N) with hLdef
  have hL0 : 0 ≤ Ld := log_nonneg (by linarith)
  have hLd : Ld = log 2 + log N := log_mul (by norm_num) (by linarith)
  have hlogN : 0 ≤ log (N:ℝ) := log_nonneg hN1
  -- the target is at least `log (2N)`
  set Cs := C
  have hCs : 0 ≤ Cs := Cpos.le
  have hbase : Ld ≤ δ * (Cs + δ) / ((Cs + δ) + δ) * ((N:ℝ) - 1) + 2 * Ld + δ := by
    have : 0 ≤ δ * (Cs + δ) / ((Cs + δ) + δ) * ((N:ℝ) - 1) :=
      mul_nonneg (div_nonneg (mul_nonneg hδ.le (by linarith)) (by linarith)) (by linarith)
    linarith
  -- logs of the stationary masses
  have lpi1 : ∀ x ∈ G.V, log (G.pi1 p x) = log (A x) - log ZA := fun x hx => by
    rw [e1 x hx, log_div (hA x hx).ne' hZA.ne']
  have lpi0 : ∀ x ∈ G.V, log (G.pi0 p x) = log (B x) - log ZB := fun x hx => by
    rw [e0 x hx, log_div (hB x hx).ne' hZB.ne']
  have lZA : log ZA ≤ log N + log (A t) := by
    rw [← log_mul (by linarith) (hA t ht).ne']; exact log_le_log hZA ZAle
  have lZB : log ZB ≤ log N + log (B b) := by
    rw [← log_mul (by linarith) (hB b hb).ne']; exact log_le_log hZB ZBle
  have lZA' : log (A t) ≤ log ZA := log_le_log (hA t ht) (single_le_sum (fun y hy => (hA y hy).le) ht)
  have lZB' : log (B b) ≤ log ZB := log_le_log (hB b hb) (single_le_sum (fun y hy => (hB y hy).le) hb)
  have lhalf : ∀ z, 0 < z → log ((1/2) * z) = -log 2 + log z := fun z hz => by
    rw [log_mul (by norm_num) hz.ne', one_div, log_inv]
  -- case split on the extreme states
  by_cases c1 : G.pi1 p t < G.pi0 p t
  · have h := hPe t ht
    rw [min_eq_right c1.le] at h
    have : 1 / N ≤ G.pi1 p t := by
      rw [e1 t ht, div_le_div_iff₀ (by linarith) hZA]; linarith
    have hy : y ≤ Ld := by
      have l := log_le_log (mul_pos (by norm_num) (by positivity)) (le_trans (mul_le_mul_of_nonneg_left this (by norm_num)) h)
      rw [lhalf _ (by positivity), one_div, log_inv] at l
      linarith
    rw [← hnR] at hbase ⊢
    linarith
  by_cases c2 : G.pi0 p b < G.pi1 p b
  · have h := hPe b hb
    rw [min_eq_left c2.le] at h
    have : 1 / N ≤ G.pi0 p b := by
      rw [e0 b hb, div_le_div_iff₀ (by linarith) hZB]; linarith
    have hy : y ≤ Ld := by
      have l := log_le_log (mul_pos (by norm_num) (by positivity)) (le_trans (mul_le_mul_of_nonneg_left this (by norm_num)) h)
      rw [lhalf _ (by positivity), one_div, log_inv] at l
      linarith
    rw [← hnR] at hbase ⊢
    linarith
  push_neg at c1 c2
  -- Step 1
  have pt := hPe t ht
  rw [min_eq_left c1] at pt
  have pb := hPe b hb
  rw [min_eq_right c2] at pb
  have lpt := log_le_log (mul_pos (by norm_num) (hpi0 t ht)) pt
  have lpb := log_le_log (mul_pos (by norm_num) (hpi1 b hb)) pb
  rw [lhalf _ (hpi0 t ht), lpi0 t ht] at lpt
  rw [lhalf _ (hpi1 b hb), lpi1 b hb] at lpb
  set Dt := G.Qw t w / A t
  set Db := G.swap.Qw b w / B b
  have hDt : 0 ≤ Dt := div_nonneg (Qw_nonneg _ _ (exp_pos _).le) (hA t ht).le
  have hDb : 0 ≤ Db := div_nonneg (Qw_nonneg _ _ (exp_pos _).le) (hB b hb).le
  have Bsum : ∀ x ∈ G.V, B x = ∑ S ∈ G.trees x, w ^ ((G.V.erase x).card - S.card) := by
    intro x _
    show G.swap.Pw x w = _
    unfold Pw
    exact sum_swap x (fun k => w ^ k)
  have Asum : ∀ x ∈ G.V, A x = ∑ S ∈ G.swap.trees x, w ^ ((G.swap.V.erase x).card - S.card) := by
    intro x _
    show G.Pw x w = _
    rw [sum_swap x (fun k => w ^ ((G.swap.V.erase x).card - k))]
    unfold Pw
    apply sum_congr rfl
    intro S hS
    congr 1
    show S.card = (G.V.erase x).card - ((G.V.erase x).card - S.card)
    have := card_le_card (mem_trees.mp hS).1
    omega
  have J1 := tree_jensen G (hT t ht) δ
  rw [← Bsum t ht, hn t ht] at J1
  have J2 := tree_jensen G.swap (hTs b hb) δ
  rw [← Asum b hb] at J2
  change log (B b) - log (A b) ≤ δ * ((G.V.erase b).card - 2 * Db) at J2
  rw [hn b hb] at J2
  change log (A t) - log (B t) ≤ δ * (n - 2 * Dt) at J1
  have h1 : 2 * y - 2 * Ld ≤ 2 * δ * n - 2 * δ * (Dt + Db) := by
    linarith [lpt, lpb, lZA, lZB, J1, J2, hydef, hLd]
  -- Step 2 at the undecided state
  have pm := hPe m hm
  have lmin : log (min (G.pi0 p m) (G.pi1 p m)) ≥
      (log (G.pi0 p m) + log (G.pi1 p m) - δ) / 2 := by
    have hc := abs_le.mp hcut
    rcases min_cases (G.pi0 p m) (G.pi1 p m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have lpm := log_le_log (mul_pos (by norm_num) (lt_min (hpi0 m hm) (hpi1 m hm))) pm
  rw [lhalf _ (lt_min (hpi0 m hm) (hpi1 m hm))] at lpm
  rw [lpi0 m hm, lpi1 m hm] at lmin
  have CS := tree_cs G m δ
  rw [← Bsum m hm, hn m hm] at CS
  set T := ((G.trees m).card : ℝ)
  have hT1 : 1 ≤ T := Nat.one_le_cast.mpr (card_pos.mpr (hT m hm))
  have lCS : 2 * log T - δ * n ≤ log (A m) + log (B m) := by
    have l := log_le_log (mul_pos (by positivity) (exp_pos _)) CS
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (hA m hm).ne' (hB m hm).ne',
      log_pow] at l
    push_cast at l
    linarith
  -- Step 3: the sharp tree entropy bound at both extreme states
  have tb1 := (tsharp G ht hm (hT t ht) (hirr.2 t ht m hm)).2 w (exp_pos _).le
    (exp_le_one_iff.mpr (by linarith))
  have tb2 := (tsharp G.swap hb hm (hTs b hb) (conn_swap.mpr (hirr.2 b hb m hm))).2 w
    (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
  rw [card_swap] at tb2
  have T1 := log_tbound (hA t ht) tb1
  have T2 := log_tbound (hB b hb) tb2
  change log (A t) ≤ log T + Cs * Dt at T1
  change log (B b) ≤ log T + Cs * Db at T2
  have h2 : 2 * y ≤ 2 * Ld + δ * n + Cs * (Dt + Db) + δ := by
    linarith
  have fin := final_alg hδ hCs (Nat.cast_nonneg n) hL0 (add_nonneg hDt hDb) h1 h2
  rw [hnR] at fin
  exact fin

end Graph
end SharpT
