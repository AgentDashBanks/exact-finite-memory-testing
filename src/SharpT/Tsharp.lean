import SharpT.LadderTree

/-! **Theorem `thm:Tsharp`** (tree entropy, sharp form). For every two-label graph, every
    root `t` with a tree, every `m` reachable from `t` and every `δ ≥ 0`, trees rooted at `m`
    exist and `H - ln T_m(1) ≤ (C + δ) D`, where `H` and `D` are the entropy and mean
    B-count of the law on `t`-trees proportional to `e^{-δ K}`. -/
noncomputable section
namespace SharpT
open Finset Real

namespace Graph

/-- Weighted tree count and weighted B-count, `w = e^{-δ}`. -/
def Pw (G : Graph) (t : ℕ) (w : ℝ) : ℝ := ∑ S ∈ G.trees t, w ^ S.card
def Qw (G : Graph) (t : ℕ) (w : ℝ) : ℝ := ∑ S ∈ G.trees t, w ^ S.card * S.card

/-- The theorem in unnormalized form: `P ln P ≤ P ln T_m + C Σ w^K K`. -/
def TBound (G : Graph) (t m : ℕ) : Prop :=
  ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    G.Pw t w * log (G.Pw t w) ≤ G.Pw t w * log (G.trees m).card + C * G.Qw t w

def Claim (n : ℕ) : Prop :=
  ∀ G : Graph, G.V.card = n → ∀ t m, t ∈ G.V → m ∈ G.V → (G.trees t).Nonempty →
    G.Conn t m → (G.trees m).Nonempty ∧ G.TBound t m

lemma Qw_nonneg (G : Graph) (t : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ G.Qw t w :=
  sum_nonneg fun S _ => mul_nonneg (pow_nonneg hw _) (Nat.cast_nonneg _)

lemma Pw_nonneg (G : Graph) (t : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ G.Pw t w :=
  sum_nonneg fun S _ => pow_nonneg hw _

/-- `t = m`: the weighted count is at most the count. -/
lemma same_root (G : Graph) (t : ℕ) : G.TBound t t := by
  intro w hw0 hw1
  have hP0 := G.Pw_nonneg t hw0
  have hQ0 := G.Qw_nonneg t hw0
  have hle : G.Pw t w ≤ (G.trees t).card := by
    unfold Pw
    calc ∑ S ∈ G.trees t, w ^ S.card ≤ ∑ S ∈ G.trees t, (1:ℝ) :=
          sum_le_sum fun S _ => pow_le_one₀ hw0 hw1
      _ = (G.trees t).card := by simp
  rcases hP0.eq_or_lt with e | p
  · rw [← e]
    simp only [zero_mul, zero_add]
    exact mul_nonneg Cpos.le hQ0
  · have l := log_le_log p hle
    nlinarith [mul_le_mul_of_nonneg_left l p.le, mul_nonneg Cpos.le hQ0]

lemma combine {P1 P0 Q1 Q0 M1 M0 : ℝ} (hP1 : 0 ≤ P1) (hP0 : 0 ≤ P0) (hM1 : 0 ≤ M1)
    (hM0 : 0 ≤ M0) (h1 : 0 < P1 → 0 < M1) (h0 : 0 < P0 → 0 < M0)
    (b1 : P1 * log P1 ≤ P1 * log M1 + C * Q1) (b0 : P0 * log P0 ≤ P0 * log M0 + C * Q0) :
    (P1 + P0) * log (P1 + P0) ≤ (P1 + P0) * log (M1 + M0) + C * (Q1 + Q0) := by
  have := logsum hP1 hP0 hM1 hM0 h1 h0
  have e : C * (Q1 + Q0) = C * Q1 + C * Q0 := by ring
  linarith

/-! ### One elimination step -/

section step
variable {n : ℕ} (ih : ∀ n' < n, Claim n') {G : Graph} (hn : G.V.card = n) {t m v : ℕ}
  (ht : t ∈ G.V) (hm : m ∈ G.V) (hv : v ∈ G.V) (hvt : v ≠ t) (hvm : v ≠ m)
  (hconn : ∀ (c : Bool) (h1 : G.lbl c v ∈ G.V) (h2 : G.lbl c v ≠ v),
    (G.elim v (G.lbl c v) h1 h2).Conn t m)
include ih hn ht hm hv hvt hvm hconn

lemma branch_nonempty (c : Bool) (hne : (G.br t v c).Nonempty) : (G.br m v c).Nonempty := by
  by_cases hl : G.lbl c v = v
  · rw [br_loop hv hvt hl] at hne
    exact absurd hne (by simp)
  · have h1 := lbl_mem (c := c) hv
    set G' := G.elim v (G.lbl c v) h1 hl
    have hcard : G'.V.card = n - 1 := by
      show (G.V.erase v).card = n - 1
      rw [card_erase_of_mem hv, hn]
    have hn0 : 0 < n := by rw [← hn]; exact card_pos.mpr ⟨v, hv⟩
    have ht' : t ∈ G'.V := mem_erase.mpr ⟨fun e => hvt e.symm, ht⟩
    have hm' : m ∈ G'.V := mem_erase.mpr ⟨fun e => hvm e.symm, hm⟩
    rw [br_elim hv hvt h1 hl] at hne
    have hT' : (G'.trees t).Nonempty := by
      obtain ⟨S, hS⟩ := hne
      obtain ⟨S', hS', -⟩ := mem_image.mp hS
      exact ⟨S', hS'⟩
    obtain ⟨S, hS⟩ := (ih (n-1) (by omega) G' hcard t m ht' hm' hT' (hconn c h1 hl)).1
    rw [br_elim hv hvm h1 hl]
    exact ⟨_, mem_image_of_mem _ hS⟩

lemma branch_bound (c : Bool) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ ∑ S ∈ G.br t v c, w ^ S.card ∧ 0 ≤ ((G.br m v c).card : ℝ) ∧
    (0 < ∑ S ∈ G.br t v c, w ^ S.card → 0 < ((G.br m v c).card : ℝ)) ∧
    (∑ S ∈ G.br t v c, w ^ S.card) * log (∑ S ∈ G.br t v c, w ^ S.card) ≤
      (∑ S ∈ G.br t v c, w ^ S.card) * log (G.br m v c).card +
      C * ∑ S ∈ G.br t v c, w ^ S.card * S.card := by
  have hP0 : 0 ≤ ∑ S ∈ G.br t v c, w ^ S.card := sum_nonneg fun S _ => pow_nonneg hw0 _
  have hQ0 : 0 ≤ ∑ S ∈ G.br t v c, w ^ S.card * S.card :=
    sum_nonneg fun S _ => mul_nonneg (pow_nonneg hw0 _) (Nat.cast_nonneg _)
  refine ⟨hP0, Nat.cast_nonneg _, ?_, ?_⟩
  · intro hpos
    have hne : (G.br t v c).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨S, hS⟩ := branch_nonempty ih hn ht hm hv hvt hvm hconn c hne
    exact_mod_cast card_pos.mpr ⟨S, hS⟩
  by_cases hl : G.lbl c v = v
  · rw [br_loop hv hvt hl]
    simp
  have h1 := lbl_mem (c := c) hv
  set G' := G.elim v (G.lbl c v) h1 hl
  have hcard : G'.V.card = n - 1 := by
    show (G.V.erase v).card = n - 1
    rw [card_erase_of_mem hv, hn]
  have hn0 : 0 < n := by rw [← hn]; exact card_pos.mpr ⟨v, hv⟩
  have ht' : t ∈ G'.V := mem_erase.mpr ⟨fun e => hvt e.symm, ht⟩
  have hm' : m ∈ G'.V := mem_erase.mpr ⟨fun e => hvm e.symm, hm⟩
  have hvG : v ∉ G'.V := not_mem_erase v G.V
  have notin : ∀ r, ∀ S ∈ G'.trees r, v ∉ S :=
    fun r S hS h => hvG (mem_of_mem_erase ((mem_trees.mp hS).1 h))
  by_cases hT' : (G'.trees t).Nonempty
  · obtain ⟨-, bd⟩ := ih (n-1) (by omega) G' hcard t m ht' hm' hT' (hconn c h1 hl)
    have bd := bd w hw0 hw1
    set κ : ℝ := if c then w else 1 with hκ
    have hκ0 : 0 ≤ κ := by rw [hκ]; split_ifs <;> linarith
    have hκ1 : κ ≤ 1 := by rw [hκ]; split_ifs <;> linarith
    have eP : ∑ S ∈ G.br t v c, w ^ S.card = κ * G'.Pw t w := by
      rw [br_elim hv hvt h1 hl, sum_image (lift_injOn c hvG)]
      unfold Pw
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [card_lift c (notin t S hS), hκ]
      cases c <;> simp [pow_succ, mul_comm]
    have eQ : κ * G'.Qw t w ≤ ∑ S ∈ G.br t v c, w ^ S.card * S.card := by
      rw [br_elim hv hvt h1 hl, sum_image (lift_injOn c hvG)]
      unfold Qw
      rw [mul_sum]
      apply sum_le_sum
      intro S hS
      rw [card_lift c (notin t S hS), hκ]
      cases c
      · simp
      · simp only [if_true, pow_succ, Nat.cast_add, Nat.cast_one]
        have := pow_nonneg hw0 S.card
        nlinarith [mul_nonneg hw0 this]
    have eM : (G.br m v c).card = (G'.trees m).card := by
      rw [br_elim hv hvm h1 hl, card_image_of_injOn (lift_injOn c hvG)]
    rw [eP, eM]
    exact scale_step hκ0 hκ1 (G'.Pw_nonneg t hw0) eQ (G'.Qw_nonneg t hw0) bd
  · have he : G.br t v c = ∅ := by
      rw [br_elim hv hvt h1 hl, not_nonempty_iff_eq_empty.mp hT', image_empty]
    rw [he]
    simp

/-- Eliminating `v` reduces the theorem to two smaller graphs. -/
theorem elim_case (hT : (G.trees t).Nonempty) : (G.trees m).Nonempty ∧ G.TBound t m := by
  constructor
  · obtain ⟨S, hS⟩ := hT
    have hne : (G.br t v (decide (v ∈ S))).Nonempty := ⟨S, mem_filter.mpr ⟨hS, rfl⟩⟩
    obtain ⟨S2, hS2⟩ := branch_nonempty ih hn ht hm hv hvt hvm hconn _ hne
    exact ⟨S2, (mem_filter.mp hS2).1⟩
  · intro w hw0 hw1
    obtain ⟨p1, m1, i1, b1⟩ := branch_bound ih hn ht hm hv hvt hvm hconn true hw0 hw1
    obtain ⟨p0, m0, i0, b0⟩ := branch_bound ih hn ht hm hv hvt hvm hconn false hw0 hw1
    unfold Pw Qw
    rw [trees_split (G := G) t v (fun S => w ^ S.card),
      trees_split (G := G) t v (fun S => w ^ S.card * S.card), card_trees_split (G := G) m v]
    push_cast
    exact combine p1 p0 m1 m0 i1 i0 b1 b0

end step

/-! ### All vertices on a shortest walk: the ladder -/

lemma ladder_case {G : Graph} {t m L : ℕ} {x : ℕ → ℕ} (mw : G.MinWalk t m L x)
    (ht : t ∈ G.V) (hL : 0 < L) (hT : (G.trees t).Nonempty)
    (hall : ∀ v ∈ G.V, ∃ i ≤ L, x i = v)
    (hnd : ¬ ∃ i, 0 < i ∧ i < L ∧ (G.a (x i) = x i ∨ G.a (x i) = x (i+1)) ∧
      (G.b (x i) = x i ∨ G.b (x i) = x (i+1))) :
    (G.trees m).Nonempty ∧ G.TBound t m := by
  have xmem := walk_mem mw.walk (by rw [mw.start]; exact ht)
  have hV : G.V = (range (L+1)).image x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := hall y hy
      exact mem_image_of_mem x (mem_range.mpr (by omega))
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact xmem i (by have := mem_range.mp hi; omega)
  have hx := mw.injOn
  set H := G.relabel x L hV with hH
  have injE : ∀ j k, j ≤ L → k ≤ L → (x j = x k ↔ j = k) := fun j k hj hk =>
    ⟨fun e => hx (mem_coe.mpr (mem_range.mpr (by omega))) (mem_coe.mpr (mem_range.mpr (by omega))) e,
     fun e => by rw [e]⟩
  have ha : ∀ i ≤ L, x (H.a i) = G.a (x i) ∧ H.a i ≤ L := fun i hi => by
    have s := idx_spec hV (G.ha _ (xmem i hi))
    exact ⟨s.2, Nat.lt_succ_iff.mp s.1⟩
  have hb : ∀ i ≤ L, x (H.b i) = G.b (x i) ∧ H.b i ≤ L := fun i hi => by
    have s := idx_spec hV (G.hb _ (xmem i hi))
    exact ⟨s.2, Nat.lt_succ_iff.mp s.1⟩
  have hedgeA : ∀ i ≤ L, H.a i ≤ i+1 := fun i hi =>
    mw.edge (ha i hi).2 (Or.inl (ha i hi).1)
  have hedgeB : ∀ i ≤ L, H.b i ≤ i+1 := fun i hi =>
    mw.edge (hb i hi).2 (Or.inr (hb i hi).1)
  have hfwd : ∀ i < L, H.a i = i+1 ∨ H.b i = i+1 := by
    intro i hi
    rcases mw.walk i hi with e | e
    · left
      rw [← injE _ _ (ha i hi.le).2 (by omega), (ha i hi.le).1, e]
    · right
      rw [← injE _ _ (hb i hi.le).2 (by omega), (hb i hi.le).1, e]
  have hTH : (H.trees 0).Nonempty := by
    rw [← mw.start, trees_relabel hV hx (show 0 < L+1 by omega)] at hT
    obtain ⟨S, hS⟩ := hT
    obtain ⟨S'', h'', -⟩ := mem_image.mp hS
    exact ⟨S'', h''⟩
  have sh : H.LadderShape L := by
    refine ⟨rfl, hL, ?_, ?_⟩
    · intro i h0 hi
      have nd : ¬((G.a (x i) = x i ∨ G.a (x i) = x (i+1)) ∧
          (G.b (x i) = x i ∨ G.b (x i) = x (i+1))) := fun h => hnd ⟨i, h0, hi, h.1, h.2⟩
      rw [← (ha i hi.le).1, ← (hb i hi.le).1,
        injE _ _ (ha i hi.le).2 hi.le, injE _ _ (ha i hi.le).2 (by omega),
        injE _ _ (hb i hi.le).2 hi.le, injE _ _ (hb i hi.le).2 (by omega)] at nd
      have := hedgeA i hi.le
      have := hedgeB i hi.le
      have := hfwd i hi
      omega
    · obtain ⟨S, hS⟩ := hTH
      have r := (mem_trees.mp hS).2 L (mem_range.mpr (by omega))
      by_cases c1 : H.a L < L
      · exact Or.inl c1
      by_cases c2 : H.b L < L
      · exact Or.inr c2
      exfalso
      have e1 : H.a L = L := by have := (ha L le_rfl).2; omega
      have e2 : H.b L = L := by have := (hb L le_rfl).2; omega
      apply reach_closed r (· = L) _ (by omega) rfl
      intro z hz
      rw [hz]
      unfold step
      rw [if_neg (by omega)]
      split_ifs
      · exact e2
      · exact e1
  have hTm : (G.trees m).Nonempty := by
    rw [← mw.fin, trees_relabel hV hx (show L < L+1 by omega)]
    obtain ⟨S, hS⟩ := tree_top (H := H) rfl hfwd
    exact ⟨_, mem_image_of_mem _ hS⟩
  refine ⟨hTm, ?_⟩
  intro w hw0 hw1
  have hT1 : (1:ℝ) ≤ (G.trees m).card := by exact_mod_cast card_pos.mpr hTm
  have eP : G.Pw t w = ∑ S ∈ H.trees 0, w ^ S.card := by
    unfold Pw
    rw [← mw.start]
    exact sum_relabel hV hx (show 0 < L+1 by omega) (fun k => w ^ k)
  have eQ : G.Qw t w = ∑ S ∈ H.trees 0, w ^ S.card * S.card := by
    unfold Qw
    rw [← mw.start]
    exact sum_relabel hV hx (show 0 < L+1 by omega) (fun k => w ^ k * k)
  have wl := weighted_ladder (ladS H L) (L+1) (lad_ladS sh) (ladLab H L) hw0 hw1
  dsimp only at wl
  rw [← trees_ladder sh] at wl
  rw [eP, eQ]
  have hP0 : 0 ≤ ∑ S ∈ H.trees 0, w ^ S.card := sum_nonneg fun S _ => pow_nonneg hw0 _
  have hlog : 0 ≤ log ((G.trees m).card : ℝ) := log_nonneg hT1
  nlinarith [mul_nonneg hP0 hlog]

/-! ### The induction on the number of vertices -/

theorem claim : ∀ n, Claim n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn t m ht hm hT hconn
  by_cases htm : t = m
  · subst htm
    exact ⟨hT, same_root G t⟩
  obtain ⟨L, x, mw⟩ := exists_minWalk hconn
  have hL : 0 < L := by
    by_contra h
    have e : L = 0 := by omega
    have := mw.fin
    rw [e, mw.start] at this
    exact htm this
  have xmem := walk_mem mw.walk (by rw [mw.start]; exact ht)
  by_cases off : ∃ v ∈ G.V, ∀ i ≤ L, x i ≠ v
  · obtain ⟨v, hv, hoff⟩ := off
    refine elim_case ih hn ht hm hv
      (fun e => hoff 0 (Nat.zero_le _) (mw.start.trans e.symm))
      (fun e => hoff L le_rfl (mw.fin.trans e.symm)) ?_ hT
    intro c h1 h2
    exact ⟨L, x, mw.start, mw.fin, walk_elim mw.walk hoff⟩
  push_neg at off
  by_cases dbl : ∃ i, 0 < i ∧ i < L ∧ (G.a (x i) = x i ∨ G.a (x i) = x (i+1)) ∧
      (G.b (x i) = x i ∨ G.b (x i) = x (i+1))
  · obtain ⟨i, hi0, hiL, hA, hB⟩ := dbl
    have hvt : x i ≠ t := by
      rw [← mw.start]
      exact (mw.inj hi0 hiL.le).symm
    have hvm : x i ≠ m := by
      rw [← mw.fin]
      exact mw.inj hiL le_rfl
    refine elim_case ih hn ht hm (xmem i hiL.le) hvt hvm ?_ hT
    intro c h1 h2
    have hc : G.lbl c (x i) = x i ∨ G.lbl c (x i) = x (i+1) := by
      cases c
      · simpa [lbl] using hA
      · simpa [lbl] using hB
    rcases hc with e | e
    · exact absurd e h2
    · exact conn_skip mw hi0 hiL e
  · exact ladder_case mw ht hL hT off dbl

/-- **Theorem `thm:Tsharp`, unnormalized**: `P ln P ≤ P ln T_m + C Σ w^K K`. -/
theorem tsharp (G : Graph) {t m : ℕ} (ht : t ∈ G.V) (hm : m ∈ G.V)
    (hT : (G.trees t).Nonempty) (hconn : G.Conn t m) :
    (G.trees m).Nonempty ∧ G.TBound t m :=
  claim _ G rfl t m ht hm hT hconn

/-! ### The entropy form -/

/-- Probability of a `t`-tree under the tilt `e^{-δ K}`. -/
def prob (G : Graph) (t : ℕ) (δ : ℝ) (S : Finset ℕ) : ℝ :=
  exp (-δ) ^ S.card / G.Pw t (exp (-δ))

def entropy (G : Graph) (t : ℕ) (δ : ℝ) : ℝ :=
  -∑ S ∈ G.trees t, G.prob t δ S * log (G.prob t δ S)

/-- Mean number of B labels. -/
def cost (G : Graph) (t : ℕ) (δ : ℝ) : ℝ := ∑ S ∈ G.trees t, G.prob t δ S * S.card

/-- **Theorem `thm:Tsharp`**: `H - ln T_m(1) ≤ (C + δ) D`. -/
theorem tree_entropy (G : Graph) {t m : ℕ} (ht : t ∈ G.V) (hm : m ∈ G.V)
    (hT : (G.trees t).Nonempty) (hconn : G.Conn t m) {δ : ℝ} (hδ : 0 ≤ δ) :
    G.entropy t δ - log (G.trees m).card ≤ (C + δ) * G.cost t δ := by
  set w := exp (-δ) with hw
  have hw0 : 0 < w := exp_pos _
  have hw1 : w ≤ 1 := by rw [hw]; exact exp_le_one_iff.mpr (by linarith)
  obtain ⟨-, bd⟩ := tsharp G ht hm hT hconn
  have bd := bd w hw0.le hw1
  set P := G.Pw t w with hP
  have hPpos : 0 < P := by
    obtain ⟨S, hS⟩ := hT
    rw [hP]
    unfold Pw
    exact sum_pos (fun S _ => pow_pos hw0 _) ⟨S, hS⟩
  have hcost : G.cost t δ = G.Qw t w / P := by
    unfold cost prob Qw
    rw [← hw, ← hP, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro S _
    ring
  have hsum1 : ∑ S ∈ G.trees t, G.prob t δ S = 1 := by
    unfold prob
    rw [← hw, ← hP]
    simp only [div_eq_mul_inv]
    rw [← sum_mul]
    unfold Pw at hP
    rw [← hP, mul_inv_cancel₀ hPpos.ne']
  have hent : G.entropy t δ = log P + δ * G.cost t δ := by
    unfold entropy
    have e : ∀ S ∈ G.trees t, G.prob t δ S * log (G.prob t δ S) =
        G.prob t δ S * (-(δ * S.card) - log P) := by
      intro S _
      unfold prob
      rw [← hw, ← hP, log_div (pow_pos hw0 _).ne' hPpos.ne', log_pow, hw, log_exp]
      ring
    rw [sum_congr rfl e]
    unfold cost
    have e2 : ∑ S ∈ G.trees t, G.prob t δ S * (-(δ * S.card) - log P) =
        -(δ * ∑ S ∈ G.trees t, G.prob t δ S * S.card) -
          log P * ∑ S ∈ G.trees t, G.prob t δ S := by
      rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      ring
    rw [e2, hsum1]
    ring
  -- divide the unnormalized bound by P
  have key : log P ≤ log (G.trees m).card + C * (G.Qw t w / P) := by
    have := div_le_div_of_nonneg_right bd hPpos.le
    rw [mul_comm P (log P), mul_div_assoc, div_self hPpos.ne', mul_one] at this
    rw [add_div, mul_comm P, mul_div_assoc, div_self hPpos.ne', mul_one, mul_div_assoc] at this
    exact this
  rw [hent, hcost]
  nlinarith [key]

end Graph
end SharpT

namespace SharpT
open Finset

/-- Non-vacuity: a two-vertex graph with a tree at `0` and `1` reachable from `0`. -/
example : ∃ G : Graph, ∃ t m : ℕ, t ∈ G.V ∧ m ∈ G.V ∧ t ≠ m ∧ (G.trees t).Nonempty ∧
    G.Conn t m := by
  let G : Graph := ⟨{0, 1}, fun u => if u = 0 then 1 else 0, fun _ => 1,
    by intro u _; by_cases h : u = 0 <;> simp [h], by intro u _; simp⟩
  refine ⟨G, 0, 1, by simp [G], by simp [G], by norm_num, ⟨∅, ?_⟩, ?_⟩
  · rw [Graph.mem_trees]
    refine ⟨empty_subset _, ?_⟩
    intro u hu
    have hu' : u = 0 ∨ u = 1 := by simpa [G] using hu
    rcases hu' with rfl | rfl
    · exact Reach.here
    · apply Reach.next
      have : G.step 0 ∅ 1 = 0 := by simp [Graph.step, G]
      rw [this]
      exact Reach.here
  · refine ⟨1, fun i => i, rfl, rfl, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    left
    simp [G]

end SharpT
