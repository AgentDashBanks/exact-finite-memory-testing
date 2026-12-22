import SharpT.Condition
import SharpT.Induction


/-! The minority-count lemma for ladders (paper, Lemma `lem:minority`):
    `Z log Z ≤ C Σ_i min(c_i, Z - c_i)` for the `Z` descent paths of any ladder,
    `c_i` of them visiting rung `i`. -/
noncomputable section
namespace SharpT
open Finset Real

/-! ### Selection, with the bounds the induction needs kept in the statement.
    Same argument as `Counts.select`, which states the balanced case without
    `u ≤ p ≤ r` and the pair cases without `a + b > 0`. -/

namespace Counts
variable {n : ℕ} (d : Counts n)

theorem select' :
    (∃ i, 0 < i ∧ i < n+2 ∧ u ≤ d.p i ∧ d.p i ≤ r) ∨
    (∃ i, i+2 < n+2 ∧ d.s (i+2) = 1 ∧ Paid (d.p (i+2)) (1-d.p (i+1)) ∧
      0 < d.p (i+2) + (1-d.p (i+1))) ∨
    (0 < n ∧ d.s (n+2) = 2 ∧ Paid (1-d.p (n+1)) (1-d.p n) ∧
      0 < (1-d.p (n+1)) + (1-d.p n)) := by
  classical
  have base : d.p 0 = 1 := d.base
  have top : d.p (n+2) = 1 := d.norm
  by_cases bal : ∃ i, i ≤ n+2 ∧ u ≤ d.p i ∧ d.p i ≤ r
  · obtain ⟨i, hi, x, y⟩ := bal
    have hz : i ≠ 0 := by intro e; rw [e,base] at y; linarith [r_bounds.2]
    have ht : i ≠ n+2 := by intro e; rw [e,top] at y; linarith [r_bounds.2]
    exact Or.inl ⟨i,by omega,by omega,x,y⟩
  right
  have high (i : ℕ) (hi : i ≤ n+2) (h : ¬ d.p i < u) : r < d.p i :=
    lt_of_not_ge fun y => bal ⟨i,hi,le_of_not_gt h,y⟩
  by_cases low : ∃ i, i < n+2 ∧ d.p i < u
  · left
    have h := Nat.find_spec low
    have prev (j : ℕ) (hj : j < Nat.find low) : r < d.p j :=
      high j (by omega) fun h' => Nat.find_min low hj ⟨by omega,h'⟩
    generalize Nat.find low = k at h prev
    obtain ⟨hk,hk'⟩ := h
    unfold u at hk'
    match k with
    | 0 => linarith [r_bounds.1]
    | 1 =>
      have step : d.s 1 = 1 := by have := d.steps 1 (by omega) (by omega); omega
      have z := d.one 0 (by omega) step
      unfold p at hk' base
      rw [z] at hk'
      linarith [mul_le_mul_of_nonneg_right (d.prefix_bound 0 (by omega)) (d.zn 0), r_bounds.1]
    | i+2 =>
      have a := prev i (by omega)
      have b := prev (i+1) (by omega)
      have bound : 4*(1-r) < 3*r := by nlinarith [r_sq, r_bounds.1]
      have step : d.s (i+2) = 1 := by
        have := d.steps (i+2) (by omega) (by omega)
        by_contra hne
        linarith [d.double_mass i hk (by omega)]
      have hb : 1 - 2 * d.p (i+2) ≤ 1 - d.p (i+1) := by
        unfold p
        rw [d.one (i+1) (by omega) step]
        linarith [mul_le_mul_of_nonneg_right (d.prefix_bound (i+1) (by omega)) (d.zn (i+1))]
      refine ⟨i,hk,step,pay (d.pn _) hk'.le (sub_nonneg.mpr (d.prob _ (by omega)))
        (by unfold u; linarith) hb, ?_⟩
      linarith [r_bounds.1]
  right
  have allhigh (i : ℕ) (hi : i < n+2) := high i hi.le fun h => low ⟨i,hi,h⟩
  have a := allhigh (n+1) (by omega)
  have b := allhigh n (by omega)
  have t : d.s (n+2) = 2 := by
    have ht := d.top
    have hs := (d.steps (n+2) (by omega) (by omega)).2
    by_contra hne
    obtain ⟨i,hi⟩ : ∃ i, i+1 = n := ⟨n-1,by omega⟩
    have hm := d.triple_mass i hi (by rw [show i+3=n+2 by omega]; omega)
    rw [show i+2=n+1 by omega, hi] at hm
    have bound : 4*(1-r) < 3*r := by nlinarith [r_sq,r_bounds.1]
    linarith [allhigh i (by omega)]
  have eq : d.p n = 2*(1-d.p (n+1)) := by
    unfold p
    rw [d.top_prefix.1,d.top_prefix.2]
    have e := d.norm
    rw [d.two_exact n le_rfl t] at e
    linarith
  have nz : 0 < n := by
    by_contra h
    have e : n = 0 := by omega
    have f : d.p n = 1 := (congrArg d.p e).trans base
    linarith [r_bounds.1]
  refine ⟨nz,t,pay (sub_nonneg.mpr (d.prob _ (by omega))) (by unfold u; linarith)
    (sub_nonneg.mpr (d.prob _ (by omega))) (by unfold u; linarith) (by linarith), ?_⟩
  linarith [r_bounds.1]

end Counts

/-! ### Real path counts form a `Counts` -/

lemma ev_true (F : Fam) (x : ℕ) : ev F x true = F.filter (x ∈ ·) := rfl
lemma ev_false (F : Fam) (x : ℕ) : ev F x false = F.filter (x ∉ ·) := rfl

/-- Path counts of a ladder with no dead rung and a genuine choice at the top. -/
def mkCounts (s : ℕ → ℕ) (n : ℕ) (hs : Lad s) (alive : ∀ j, 0 < j → j ≤ n+2 → 1 ≤ s j)
    (top : 2 ≤ s (n+2)) (hN : 0 < (paths s 0 (n+2)).card) : Counts n where
  s := s
  Z := fun j => ((paths s 0 j).card : ℝ)
  V := fun i => ((paths s i (n+2)).card : ℝ) / (paths s 0 (n+2)).card
  steps := fun j h0 hj => ⟨alive j h0 hj, hs j⟩
  top := top
  zn := fun _ => Nat.cast_nonneg _
  vn := fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  down := by
    intro j _
    rw [card_top (show 0 < j+1 by omega), Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp_all
  up := by
    intro i hi
    rw [card_bot hi, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp [div_eq_mul_inv]
  base := by
    have hNne : ((paths s 0 (n+2)).card : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [paths_self, card_singleton, Nat.cast_one, mul_one, div_self hNne]
  norm := by
    have hNne : ((paths s 0 (n+2)).card : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [paths_self, card_singleton, Nat.cast_one, one_div, inv_mul_cancel₀ hNne]
  prob := by
    intro i _
    have hNr : (0:ℝ) < (paths s 0 (n+2)).card := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, div_le_one hNr]
    have := card_filter_le (paths s 0 (n+2)) (i ∈ ·)
    rw [card_mid] at this
    exact_mod_cast this

lemma mkCounts_p {s : ℕ → ℕ} {n : ℕ} {hs : Lad s} {alive : ∀ j, 0 < j → j ≤ n+2 → 1 ≤ s j}
    {top : 2 ≤ s (n+2)} {hN : 0 < (paths s 0 (n+2)).card} (i : ℕ) :
    (mkCounts s n hs alive top hN).p i =
      (cnt (paths s 0 (n+2)) i : ℝ) / (paths s 0 (n+2)).card := by
  unfold Counts.p
  show ((paths s i (n+2)).card : ℝ) / _ * (paths s 0 i).card = _
  unfold cnt
  rw [ev_true, card_mid]
  push_cast
  ring

lemma ev_false_frac (G : Fam) (x : ℕ) (hN : 0 < G.card) :
    ((ev G x false).card : ℝ) / G.card = 1 - (cnt G x : ℝ) / G.card := by
  have hNne : (G.card : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have s := card_ev_add G x true
  simp only [Bool.not_true] at s
  have s' : ((ev G x true).card : ℝ) + (ev G x false).card = G.card := by exact_mod_cast s
  unfold cnt
  rw [eq_sub_iff_add_eq, div_add_div_same, div_eq_one_iff_eq hNne]
  linarith

lemma pos_of_frac {G : Fam} {a b : ℕ} (h : 0 < (a : ℝ) / G.card + (b : ℝ) / G.card) :
    0 < a + b := by
  by_contra hc
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  rw [ha, hb] at h
  simp at h

/-! ### Every ladder with two or more paths offers a good split -/

theorem good_ladder : ∀ L (s : ℕ → ℕ), Lad s → 2 ≤ (paths s 0 L).card →
    Good (paths s 0 L) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro s hs hN
  by_cases dead : ∃ y, 0 < y ∧ y ≤ L ∧ s y = 0
  · -- a dead rung: delete it
    obtain ⟨y, hy0, hyL, hy⟩ := dead
    rcases eq_or_lt_of_le hyL with h | h
    · subst h
      rw [dead_top hy hy0] at hN
      simp at hN
    · have inj := (skipE_strictMono y).injective
      have e1 : paths s 0 L =
          (paths (skipS s y) 0 (L-1)).image (fun b => b.image (skipE y)) := by
        rw [← dead_paths (L := L) hy hy0]
        exact skip_paths hy0 h
      have hφ : Set.InjOn (fun b : Finset ℕ => b.image (skipE y))
          ↑(paths (skipS s y) 0 (L-1)) := (image_injective inj).injOn
      rw [e1] at hN ⊢
      rw [card_image_of_injOn hφ] at hN
      exact good_image hφ inj (fun b _ x => inj.mem_finset_image)
        (ih (L-1) (by omega) _ (lad_skip hs y) hN)
  push_neg at dead
  have L0 : 0 < L := by
    by_contra h
    have e : L = 0 := by omega
    subst e
    rw [paths_self] at hN
    simp at hN
  by_cases forced : s L = 1
  · -- a forced top: peel it
    have e1 := forced_top forced L0
    have notin : ∀ b ∈ paths s 0 (L-1), L ∉ b := by
      intro b hb hL
      have := ((mem_paths.mp hb).mem_Icc hL).2
      omega
    have hφ : Set.InjOn (insert L : Finset ℕ → Finset ℕ) ↑(paths s 0 (L-1)) := by
      intro x hx y hy hxy
      exact insert_cancel (notin x hx) (notin y hy) hxy
    have hc : ∀ b ∈ paths s 0 (L-1), ∀ x, skipE L x ∈ insert L b ↔ x ∈ b := by
      intro b hb x
      have hb' := mem_paths.mp hb
      unfold skipE
      split_ifs with hx
      · rw [mem_insert]
        constructor
        · rintro (h | h)
          · omega
          · exact h
        · intro h
          exact Or.inr h
      · rw [mem_insert]
        constructor
        · rintro (h | h)
          · omega
          · have := (hb'.mem_Icc h).2
            omega
        · intro h
          have := (hb'.mem_Icc h).2
          omega
    rw [e1] at hN ⊢
    rw [card_image_of_injOn hφ] at hN
    exact good_image hφ (skipE_strictMono L).injective hc (ih (L-1) (by omega) s hs hN)
  -- a genuine choice at the top: apply the selection
  have top : 2 ≤ s L := by
    have := dead L L0 le_rfl
    omega
  obtain ⟨n, rfl⟩ : ∃ n, L = n+2 := ⟨L-2, by have := hs L; omega⟩
  have alive : ∀ j, 0 < j → j ≤ n+2 → 1 ≤ s j :=
    fun j h0 hj => Nat.one_le_iff_ne_zero.mpr (dead j h0 hj)
  have hNpos : 0 < (paths s 0 (n+2)).card := by omega
  set G := paths s 0 (n+2) with hG
  have hp := mkCounts_p (hs := hs) (alive := alive) (top := top) (hN := hNpos)
  have hq := fun x => ev_false_frac G x hNpos
  rcases (mkCounts s n hs alive top hNpos).select' with
      ⟨i, -, -, lo, hi⟩ | ⟨i, -, hs1, paid, pos⟩ | ⟨-, hs2, paid, pos⟩
  · left
    rw [hp] at lo hi
    exact ⟨i, lo, hi⟩
  · right
    have hs1' : s (i+2) = 1 := hs1
    refine ⟨i+2, i+1, true, false, by omega, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      intro b hA hB
      have hA' := mem_ev.mp hA
      have hB' := mem_ev.mp hB
      have path := mem_paths.mp hA'.1
      have h2 : i+2 ∈ b := hA'.2.mpr rfl
      have h1 : i+1 ∉ b := fun h => by simpa using hB'.2.mp h
      obtain ⟨k, hk, hkj, hjump, -⟩ := path.2.2.2 (i+2) h2 (by omega)
      have e : k = i+1 := by omega
      rw [e] at hk
      exact h1 hk
    · show Counts.Paid ((cnt G (i+2) : ℝ) / G.card) (((ev G (i+1) false).card : ℝ) / G.card)
      rw [hq, ← hp, ← hp]
      exact paid
    · rw [hp, hp, ← hq] at pos
      exact pos_of_frac pos
  · right
    have hs2' : s (n+2) = 2 := hs2
    refine ⟨n+1, n, false, false, by omega, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      intro b hA hB
      have hA' := mem_ev.mp hA
      have hB' := mem_ev.mp hB
      have path := mem_paths.mp hA'.1
      have h1 : n+1 ∉ b := fun h => by simpa using hA'.2.mp h
      have h0 : n ∉ b := fun h => by simpa using hB'.2.mp h
      obtain ⟨k, hk, hkj, hjump, -⟩ := path.2.2.2 (n+2) path.2.2.1 (by omega)
      rcases (show k = n ∨ k = n+1 by omega) with e | e
      · rw [e] at hk
        exact h0 hk
      · rw [e] at hk
        exact h1 hk
    · rw [hq, hq, ← hp, ← hp]
      exact paid
    · rw [hp, hp, ← hq, ← hq] at pos
      exact pos_of_frac pos

/-! ### The class of relabelled ladders is closed under conditioning -/

/-- Path families of ladders, with rungs relabelled increasingly. -/
def LadFam (F : Fam) : Prop :=
  ∃ (s : ℕ → ℕ) (L : ℕ) (f : ℕ → ℕ), Lad s ∧ StrictMono f ∧
    F = (paths s 0 L).image (image f)

lemma ladFam_empty : LadFam ∅ := by
  refine ⟨fun _ => 0, 1, id, fun j => Nat.zero_le _, strictMono_id, ?_⟩
  rw [dead_top (s := fun _ => 0) rfl one_pos, image_empty]

lemma image_comp (G : Fam) (f g : ℕ → ℕ) :
    (G.image (image g)).image (image f) = G.image (image (f ∘ g)) := by
  rw [image_image]
  congr 1
  funext b
  exact image_image

lemma ladFam_ev {F : Fam} (hF : LadFam F) (y : ℕ) (e : Bool) : LadFam (ev F y e) := by
  obtain ⟨s, L, f, hs, hf, rfl⟩ := hF
  have hc : ∀ b ∈ paths s 0 L, ∀ x, f x ∈ b.image f ↔ x ∈ b :=
    fun b _ x => hf.injective.mem_finset_image
  have within : ∀ b ∈ paths s 0 L, ∀ x ∈ b, x ≤ L :=
    fun b hb x hx => ((mem_paths.mp hb).mem_Icc hx).2
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [ev_image hc]
    cases e
    · rw [ev_false]
      by_cases h0 : x = 0
      · subst h0
        rw [filter_false_of_mem (fun b hb h => h (mem_paths.mp hb).2.1), image_empty]
        exact ladFam_empty
      by_cases hL : L ≤ x
      · rcases eq_or_lt_of_le hL with h | h
        · subst h
          rw [filter_false_of_mem (fun b hb h => h (mem_paths.mp hb).2.2.1), image_empty]
          exact ladFam_empty
        · rw [filter_true_of_mem (fun b hb hx => by have := within b hb x hx; omega)]
          exact ⟨s, L, f, hs, hf, rfl⟩
      · rw [skip_paths (Nat.pos_of_ne_zero h0) (by omega), image_comp]
        exact ⟨skipS s x, L-1, f ∘ skipE x, lad_skip hs x, hf.comp (skipE_strictMono x), rfl⟩
    · rw [ev_true]
      by_cases hx : x ≤ L
      · rw [visit_paths hx]
        exact ⟨visitS s x, L, f, lad_visit hs x, hf, rfl⟩
      · rw [filter_false_of_mem (fun b hb h => by have := within b hb x h; omega), image_empty]
        exact ladFam_empty
  · push_neg at hy
    have hno : ∀ b' ∈ (paths s 0 L).image (image f), y ∉ b' := by
      intro b' hb' hy'
      obtain ⟨b, _, rfl⟩ := mem_image.mp hb'
      obtain ⟨z, _, hz⟩ := mem_image.mp hy'
      exact hy z hz
    cases e
    · rw [ev_false, filter_true_of_mem hno]
      exact ⟨s, L, f, hs, hf, rfl⟩
    · rw [ev_true, filter_false_of_mem hno]
      exact ladFam_empty

lemma good_ladFam {F : Fam} (hF : LadFam F) (h2 : 2 ≤ F.card) : Good F := by
  obtain ⟨s, L, f, hs, hf, rfl⟩ := hF
  have hφ : Set.InjOn (image f) ↑(paths s 0 L) := (image_injective hf.injective).injOn
  rw [card_image_of_injOn hφ] at h2
  exact good_image hφ hf.injective (fun b _ x => hf.injective.mem_finset_image)
    (good_ladder L s hs h2)

/-! ### The minority-count lemma -/

/-- **Minority count**, unnormalized: `Z log Z ≤ C Σ_i min(c_i, Z - c_i)`. -/
theorem minority (s : ℕ → ℕ) (L : ℕ) (hs : Lad s) : Bound (range (L+1)) (paths s 0 L) := by
  have hid : (image (id : ℕ → ℕ)) = id := funext fun b => image_id
  apply induct LadFam (range (L+1)) (fun F x e hF => ladFam_ev hF x e)
    (fun F hF h2 => good_ladFam hF h2)
  · exact ⟨s, L, id, hs, strictMono_id, by rw [hid, image_id]⟩
  · intro b hb x hx
    exact mem_range.mpr (by have := ((mem_paths.mp hb).mem_Icc hx).2; omega)

/-- **Minority count**, as in the paper: `log Z ≤ C Σ_i min(p_i, 1 - p_i)`. -/
theorem minority_prob (s : ℕ → ℕ) (L : ℕ) (hs : Lad s) (hZ : 0 < (paths s 0 L).card) :
    log ((paths s 0 L).card : ℝ) ≤ C * ∑ i ∈ range (L+1),
      min ((cnt (paths s 0 L) i : ℝ) / (paths s 0 L).card)
        (1 - (cnt (paths s 0 L) i : ℝ) / (paths s 0 L).card) := by
  have hZr : (0:ℝ) < (paths s 0 L).card := by exact_mod_cast hZ
  have h := minority s L hs
  unfold Bound mc at h
  have e : ∀ i, min ((cnt (paths s 0 L) i : ℝ)) ((paths s 0 L).card - cnt (paths s 0 L) i) =
      ((paths s 0 L).card : ℝ) * min ((cnt (paths s 0 L) i : ℝ) / (paths s 0 L).card)
        (1 - (cnt (paths s 0 L) i : ℝ) / (paths s 0 L).card) := by
    intro i
    rw [mul_min_of_nonneg _ _ hZr.le, mul_sub, mul_one, mul_div_cancel₀ _ hZr.ne']
  rw [sum_congr rfl (fun i _ => e i), ← mul_sum, mul_left_comm] at h
  exact le_of_mul_le_mul_left h hZr

end SharpT
