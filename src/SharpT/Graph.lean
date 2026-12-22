import SharpT.Weighted

/-! Two-label graphs and their trees (paper, Section `sec:Tsharp`, "Setting"), and the
    vertex-elimination bijection of the proof of Theorem `thm:Tsharp`. A tree rooted at `t`
    is recorded by its B-set: the vertices other than `t` that use label B. -/
noncomputable section
namespace SharpT
open Finset Real

/-- Every vertex has two labelled out-arrows, `a` (label A) and `b` (label B). -/
structure Graph where
  V : Finset ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  ha : ∀ u ∈ V, a u ∈ V
  hb : ∀ u ∈ V, b u ∈ V

/-- `u` eventually reaches `t` by iterating `f`. -/
inductive Reach (f : ℕ → ℕ) (t : ℕ) : ℕ → Prop
  | here : Reach f t t
  | next {u : ℕ} : Reach f t (f u) → Reach f t u

lemma reach_closed {f : ℕ → ℕ} {t u : ℕ} (h : Reach f t u) (Q : ℕ → Prop)
    (hQ : ∀ z, Q z → Q (f z)) (ht : ¬ Q t) : ¬ Q u := by
  induction h with
  | here => exact ht
  | next _ ih => exact fun hu => ih (hQ _ hu)

namespace Graph
variable (G : Graph)

/-- Follow the chosen label: B on `S`, A elsewhere; the root stays put. -/
def step (t : ℕ) (S : Finset ℕ) (u : ℕ) : ℕ :=
  if u = t then t else if u ∈ S then G.b u else G.a u

def IsTree (t : ℕ) (S : Finset ℕ) : Prop := ∀ u ∈ G.V, Reach (G.step t S) t u

open Classical in
/-- Trees rooted at `t`, as B-sets. -/
def trees (t : ℕ) : Finset (Finset ℕ) := (G.V.erase t).powerset.filter (G.IsTree t)

variable {G}

lemma mem_trees {t : ℕ} {S : Finset ℕ} : S ∈ G.trees t ↔ S ⊆ G.V.erase t ∧ G.IsTree t S := by
  classical
  unfold trees
  rw [mem_filter, mem_powerset]

/-- Target of label `c` at `v` (`true` = B). -/
def lbl (G : Graph) (c : Bool) (v : ℕ) : ℕ := if c then G.b v else G.a v

lemma lbl_mem {c : Bool} {v : ℕ} (hv : v ∈ G.V) : G.lbl c v ∈ G.V := by
  unfold lbl
  cases c
  · exact G.ha v hv
  · exact G.hb v hv

lemma step_eq_lbl {t v : ℕ} {S : Finset ℕ} {c : Bool} (hvt : v ≠ t)
    (hc : decide (v ∈ S) = c) : G.step t S v = G.lbl c v := by
  unfold step lbl
  rw [if_neg hvt]
  cases c <;> simp_all

/-! ### Eliminating a vertex -/

/-- Redirect arrows into `v` to `tgt`. -/
def redir (v tgt y : ℕ) : ℕ := if y = v then tgt else y

/-- Delete `v`, redirecting the arrows entering it. -/
def elim (G : Graph) (v tgt : ℕ) (htgt : tgt ∈ G.V) (hne : tgt ≠ v) : Graph where
  V := G.V.erase v
  a := fun u => redir v tgt (G.a u)
  b := fun u => redir v tgt (G.b u)
  ha := by
    intro u hu
    unfold redir
    split_ifs with h
    · exact mem_erase.mpr ⟨hne, htgt⟩
    · exact mem_erase.mpr ⟨h, G.ha u (mem_of_mem_erase hu)⟩
  hb := by
    intro u hu
    unfold redir
    split_ifs with h
    · exact mem_erase.mpr ⟨hne, htgt⟩
    · exact mem_erase.mpr ⟨h, G.hb u (mem_of_mem_erase hu)⟩

section elim
variable {v tgt t : ℕ} {htgt : tgt ∈ G.V} {hne : tgt ≠ v}

lemma elim_step {S : Finset ℕ} (hvt : v ≠ t) {u : ℕ} (hu : u ≠ v) :
    (G.elim v tgt htgt hne).step t (S.erase v) u = redir v tgt (G.step t S u) := by
  unfold step elim
  dsimp only
  by_cases h : u = t
  · rw [if_pos h, if_pos h]
    unfold redir
    rw [if_neg (fun e => hvt e.symm)]
  · rw [if_neg h, if_neg h]
    have e : u ∈ S.erase v ↔ u ∈ S := ⟨mem_of_mem_erase, fun h' => mem_erase.mpr ⟨hu, h'⟩⟩
    by_cases hs : u ∈ S
    · rw [if_pos (e.mpr hs), if_pos hs]
    · rw [if_neg (fun h' => hs (e.mp h')), if_neg hs]

lemma reach_fwd {S : Finset ℕ} {c : Bool} (hvt : v ≠ t) (hc : decide (v ∈ S) = c)
    (ht : tgt = G.lbl c v) {u : ℕ} (h : Reach (G.step t S) t u) :
    Reach ((G.elim v tgt htgt hne).step t (S.erase v)) t (redir v tgt u) := by
  induction h with
  | here =>
    unfold redir
    rw [if_neg (fun e => hvt e.symm)]
    exact Reach.here
  | @next u _ ih =>
    by_cases huv : u = v
    · subst huv
      rw [step_eq_lbl hvt hc, ← ht] at ih
      unfold redir at ih ⊢
      rw [if_neg hne] at ih
      rw [if_pos rfl]
      exact ih
    · unfold redir
      rw [if_neg huv]
      apply Reach.next
      rw [elim_step hvt huv]
      exact ih

lemma reach_bwd {S : Finset ℕ} {c : Bool} (hvt : v ≠ t) (hc : decide (v ∈ S) = c)
    (ht : tgt = G.lbl c v) {u : ℕ}
    (h : Reach ((G.elim v tgt htgt hne).step t (S.erase v)) t u) :
    u ≠ v → Reach (G.step t S) t u := by
  induction h with
  | here => exact fun _ => Reach.here
  | @next u _ ih =>
    intro huv
    rw [elim_step hvt huv] at ih
    unfold redir at ih
    by_cases hs : G.step t S u = v
    · rw [if_pos hs] at ih
      have r := ih hne
      apply Reach.next
      rw [hs]
      apply Reach.next
      rw [step_eq_lbl hvt hc, ← ht]
      exact r
    · rw [if_neg hs] at ih
      exact Reach.next (ih hs)

lemma isTree_elim {S : Finset ℕ} {c : Bool} (hv : v ∈ G.V) (hvt : v ≠ t)
    (hc : decide (v ∈ S) = c) (ht : tgt = G.lbl c v) :
    G.IsTree t S ↔ (G.elim v tgt htgt hne).IsTree t (S.erase v) := by
  constructor
  · intro h u hu
    have hu' : u ≠ v := ne_of_mem_erase hu
    have r := reach_fwd (htgt := htgt) (hne := hne) hvt hc ht (h u (mem_of_mem_erase hu))
    unfold redir at r
    rwa [if_neg hu'] at r
  · intro h u hu
    by_cases huv : u = v
    · subst huv
      apply Reach.next
      rw [step_eq_lbl hvt hc, ← ht]
      exact reach_bwd hvt hc ht (h tgt (mem_erase.mpr ⟨hne, htgt⟩)) hne
    · exact reach_bwd hvt hc ht (h u (mem_erase.mpr ⟨huv, hu⟩)) huv

end elim

/-- A label that loops at `v` is used by no tree rooted elsewhere. -/
lemma not_tree_loop {v t : ℕ} {S : Finset ℕ} {c : Bool} (hv : v ∈ G.V) (hvt : v ≠ t)
    (hc : decide (v ∈ S) = c) (hl : G.lbl c v = v) : ¬ G.IsTree t S := by
  intro h
  have r := h v hv
  apply reach_closed r (· = v) _ (fun e => hvt e.symm) rfl
  intro z hz
  rw [hz, step_eq_lbl hvt hc, hl]

/-- Trees rooted at `t` in which `v` uses label `c`. -/
def br (G : Graph) (t v : ℕ) (c : Bool) : Finset (Finset ℕ) :=
  (G.trees t).filter (fun S => decide (v ∈ S) = c)

def lift (v : ℕ) (c : Bool) (S : Finset ℕ) : Finset ℕ := if c then insert v S else S

lemma br_loop {v t : ℕ} {c : Bool} (hv : v ∈ G.V) (hvt : v ≠ t) (hl : G.lbl c v = v) :
    G.br t v c = ∅ := by
  apply filter_false_of_mem
  intro S hS hc
  exact not_tree_loop hv hvt hc hl (mem_trees.mp hS).2

lemma br_elim {v t : ℕ} {c : Bool} (hv : v ∈ G.V) (hvt : v ≠ t) (htgt : G.lbl c v ∈ G.V)
    (hne : G.lbl c v ≠ v) :
    G.br t v c = ((G.elim v (G.lbl c v) htgt hne).trees t).image (lift v c) := by
  ext S
  unfold br
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hS, hc⟩
    obtain ⟨hsub, htree⟩ := mem_trees.mp hS
    refine ⟨S.erase v, mem_trees.mpr ⟨?_, (isTree_elim hv hvt hc rfl).mp htree⟩, ?_⟩
    · intro x hx
      have hxv := ne_of_mem_erase hx
      have hx' := hsub (mem_of_mem_erase hx)
      exact mem_erase.mpr ⟨ne_of_mem_erase hx', mem_erase.mpr ⟨hxv, mem_of_mem_erase hx'⟩⟩
    · unfold lift
      cases c
      · have : v ∉ S := by simpa using hc
        simp [erase_eq_of_not_mem this]
      · have : v ∈ S := by simpa using hc
        simp [insert_erase this]
  · rintro ⟨S', hS', rfl⟩
    obtain ⟨hsub, htree⟩ := mem_trees.mp hS'
    have hvS' : v ∉ S' := fun h => by
      have := hsub h
      exact (ne_of_mem_erase (mem_of_mem_erase this)) rfl
    have hc : decide (v ∈ lift v c S') = c := by
      unfold lift
      cases c <;> simp [hvS']
    have he : (lift v c S').erase v = S' := by
      unfold lift
      cases c
      · simp [erase_eq_of_not_mem hvS']
      · simp [erase_insert hvS']
    refine ⟨mem_trees.mpr ⟨?_, ?_⟩, hc⟩
    · intro x hx
      unfold lift at hx
      cases c
      · simp only [Bool.false_eq_true, if_false] at hx
        have h1 := hsub hx
        have h2 := mem_of_mem_erase h1
        exact mem_erase.mpr ⟨ne_of_mem_erase h1, mem_of_mem_erase h2⟩
      · simp only [if_true] at hx
        rcases mem_insert.mp hx with h | h
        · rw [h]
          exact mem_erase.mpr ⟨hvt, hv⟩
        · have h1 := hsub h
          have h2 := mem_of_mem_erase h1
          exact mem_erase.mpr ⟨ne_of_mem_erase h1, mem_of_mem_erase h2⟩
    · have := (isTree_elim (htgt := htgt) (hne := hne) (S := lift v c S') hv hvt hc rfl).mpr
      rw [he] at this
      exact this htree

lemma lift_injOn {G' : Graph} {v t : ℕ} (c : Bool) (hv : v ∉ G'.V) :
    Set.InjOn (lift v c) ↑(G'.trees t) := by
  intro S1 h1 S2 h2 he
  have n1 : v ∉ S1 := fun h => hv (mem_of_mem_erase ((mem_trees.mp h1).1 h))
  have n2 : v ∉ S2 := fun h => hv (mem_of_mem_erase ((mem_trees.mp h2).1 h))
  unfold lift at he
  cases c
  · exact he
  · simp only [if_true] at he
    rw [← erase_insert n1, ← erase_insert n2, he]

lemma card_lift {v : ℕ} {S : Finset ℕ} (c : Bool) (hv : v ∉ S) :
    (lift v c S).card = S.card + (if c then 1 else 0) := by
  unfold lift
  cases c <;> simp [card_insert_of_not_mem hv]

lemma trees_split (t v : ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ G.trees t, f S = ∑ S ∈ G.br t v true, f S + ∑ S ∈ G.br t v false, f S := by
  unfold br
  rw [← sum_filter_add_sum_filter_not (G.trees t) (fun S => decide (v ∈ S) = true)]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro S _
  cases h : decide (v ∈ S) <;> simp

lemma card_trees_split (t v : ℕ) :
    (G.trees t).card = (G.br t v true).card + (G.br t v false).card := by
  have := trees_split (G := G) t v (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

end Graph

/-! ### Two analytic steps -/

lemma gibbs_term {p m P M : ℝ} (hp : 0 < p) (hm : 0 < m) (hP : 0 < P) (hM : 0 < M) :
    p * log m + p * log P - p * log p - p * log M ≤ m * P / M - p := by
  have k := log_le_sub_one_of_pos (show 0 < m*P/(p*M) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul hm.ne' hP.ne',
    log_mul hp.ne' hM.ne'] at k
  have k2 := mul_le_mul_of_nonneg_left k hp.le
  have e : p * (m*P/(p*M) - 1) = m*P/M - p := by field_simp; ring
  linarith

/-- Log-sum inequality, two terms: the relative-entropy step of the chain rule. -/
lemma logsum {p0 p1 m0 m1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1)
    (h0 : 0 < p0 → 0 < m0) (h1 : 0 < p1 → 0 < m1) :
    (p0+p1) * log (p0+p1) - (p0+p1) * log (m0+m1) ≤
      (p0 * log p0 - p0 * log m0) + (p1 * log p1 - p1 * log m1) := by
  rcases hp0.eq_or_lt with e0 | q0
  · subst e0
    simp only [zero_add, zero_mul, sub_zero]
    rcases hp1.eq_or_lt with e1 | q1
    · subst e1
      simp
    · have := log_le_log (h1 q1) (show m1 ≤ m0 + m1 by linarith)
      nlinarith
  rcases hp1.eq_or_lt with e1 | q1
  · subst e1
    simp only [add_zero, zero_mul, sub_zero]
    have := log_le_log (h0 q0) (show m0 ≤ m0 + m1 by linarith)
    nlinarith
  have hM : 0 < m0 + m1 := by linarith [h0 q0, h1 q1]
  have hP : 0 < p0 + p1 := by linarith
  have a := gibbs_term q0 (h0 q0) hP hM
  have b := gibbs_term q1 (h1 q1) hP hM
  have e : m0 * (p0+p1) / (m0+m1) + m1 * (p0+p1) / (m0+m1) = p0 + p1 := by
    field_simp
    ring
  have e2 : (p0+p1) * log (p0+p1) = p0 * log (p0+p1) + p1 * log (p0+p1) := by ring
  have e3 : (p0+p1) * log (m0+m1) = p0 * log (m0+m1) + p1 * log (m0+m1) := by ring
  rw [e2, e3]
  linarith

/-- A branch fixes one label, which scales the weights by `κ ≤ 1` and adds cost. -/
lemma scale_step {κ P' M Q' Q : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hP' : 0 ≤ P')
    (hQ : κ * Q' ≤ Q) (hQ' : 0 ≤ Q') (ih : P' * log P' ≤ P' * log M + C * Q') :
    (κ*P') * log (κ*P') ≤ (κ*P') * log M + C * Q := by
  have hQ0 : 0 ≤ Q := le_trans (mul_nonneg hκ0 hQ') hQ
  rcases hκ0.eq_or_lt with e | k0
  · subst e
    simp only [zero_mul, zero_add]
    exact mul_nonneg Cpos.le hQ0
  rcases hP'.eq_or_lt with e | p0
  · subst e
    simp only [mul_zero, zero_mul, zero_add]
    exact mul_nonneg Cpos.le hQ0
  have l : log κ ≤ 0 := log_nonpos hκ0 hκ1
  rw [log_mul k0.ne' p0.ne']
  have m1 := mul_le_mul_of_nonneg_left ih hκ0
  have m2 := mul_le_mul_of_nonneg_left hQ Cpos.le
  have m3 : κ * P' * log κ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) l
  nlinarith

end SharpT
