import SharpT.Ladder
import SharpT.Weights

/-! Weighted ladders (paper, Proposition `prop:wladder`). Label "visit" and "skip"
    at each interior rung as A and B, in either order (`lab i = true` means visiting
    rung `i` is the B option). A path's B-set lists its B choices. Pinning labels is
    conditioning, so the minority-count lemma gives `Uniform`, and the weighting
    theorem then gives `P log P ≤ C Σ w^K K`, i.e. `H ≤ (C + δ) E K` at `w = e^{-δ}`. -/
noncomputable section
namespace SharpT
open Finset Real

/-- The minority-count bound for every relabelled ladder family. -/
theorem minority_fam {F : Fam} (hF : LadFam F) (U : Finset ℕ) (hU : ∀ b ∈ F, b ⊆ U) :
    Bound U F :=
  induct LadFam U (fun _ x e hF => ladFam_ev hF x e) (fun _ hF h2 => good_ladFam hF h2) F hF hU

/-- Interior rungs where the path takes its B option. -/
def Bset (lab : ℕ → Bool) (L : ℕ) (b : Finset ℕ) : Finset ℕ :=
  (Ioo 0 L).filter (fun i => decide (i ∈ b) = lab i)

lemma bset_inj {s : ℕ → ℕ} {L : ℕ} (lab : ℕ → Bool) :
    Set.InjOn (Bset lab L) ↑(paths s 0 L) := by
  intro b1 h1 b2 h2 he
  have p1 := mem_paths.mp h1
  have p2 := mem_paths.mp h2
  ext x
  by_cases hx : 0 < x ∧ x < L
  · have k : x ∈ Bset lab L b1 ↔ x ∈ Bset lab L b2 := by rw [he]
    simp only [Bset, mem_filter, mem_Ioo, hx, true_and] at k
    cases hl : lab x <;> by_cases a : x ∈ b1 <;> by_cases c : x ∈ b2 <;> simp_all
  · rcases (show x = 0 ∨ x = L ∨ L < x by omega) with e | e | e
    · rw [e]
      exact ⟨fun _ => p2.2.1, fun _ => p1.2.1⟩
    · rw [e]
      exact ⟨fun _ => p2.2.2.1, fun _ => p1.2.2.1⟩
    · constructor
      · intro h
        have := (p1.mem_Icc h).2
        omega
      · intro h
        have := (p2.mem_Icc h).2
        omega

/-- Pinning any set of labels to A keeps a relabelled ladder family. -/
lemma ladFam_pin (lab : ℕ → Bool) (L : ℕ) :
    ∀ R : Finset ℕ, ∀ G, LadFam G → LadFam (G.filter (fun b => Disjoint R (Bset lab L b))) := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro G hG
    rw [filter_true_of_mem (fun b _ => disjoint_empty_left _)]
    exact hG
  | @insert i R hi ih =>
    intro G hG
    have e : G.filter (fun b => Disjoint (insert i R) (Bset lab L b)) =
        (G.filter (fun b => Disjoint R (Bset lab L b))).filter
          (fun b => i ∉ Bset lab L b) := by
      rw [filter_filter]
      apply filter_congr
      intro b _
      rw [disjoint_insert_left]
      tauto
    rw [e]
    have hG' := ih G hG
    by_cases hi' : 0 < i ∧ i < L
    · have h2 : (G.filter (fun b => Disjoint R (Bset lab L b))).filter
          (fun b => i ∉ Bset lab L b) =
          ev (G.filter (fun b => Disjoint R (Bset lab L b))) i (!lab i) := by
        ext b
        rw [mem_ev, mem_filter]
        simp only [Bset, mem_filter, mem_Ioo, hi', true_and]
        cases lab i <;> by_cases a : i ∈ b <;> simp [a]
      rw [h2]
      exact ladFam_ev hG' i _
    · have h2 : (G.filter (fun b => Disjoint R (Bset lab L b))).filter
          (fun b => i ∉ Bset lab L b) = G.filter (fun b => Disjoint R (Bset lab L b)) := by
        apply filter_true_of_mem
        intro b _ h
        simp only [Bset, mem_filter, mem_Ioo] at h
        exact hi' h.1
      rw [h2]
      exact hG'

/-- Double counting: total size of the sets = Σ over points of how many contain them. -/
lemma double_count (F : Fam) (U : Finset ℕ) (g : Finset ℕ → Finset ℕ)
    (h : ∀ b ∈ F, g b ⊆ U) :
    ∑ x ∈ U, (F.filter (fun b => x ∈ g b)).card = ∑ b ∈ F, (g b).card := by
  calc ∑ x ∈ U, (F.filter (fun b => x ∈ g b)).card
      = ∑ x ∈ U, ∑ b ∈ F, if x ∈ g b then 1 else 0 := by simp only [card_filter]
    _ = ∑ b ∈ F, ∑ x ∈ U, if x ∈ g b then 1 else 0 := sum_comm
    _ = ∑ b ∈ F, (U.filter (· ∈ g b)).card := by simp only [card_filter]
    _ = ∑ b ∈ F, (g b).card := by
        apply sum_congr rfl
        intro b hb
        rw [filter_mem_eq_inter, inter_eq_right.mpr (h b hb)]

/-- The uniform bound on every pinned restriction (paper, `prop:wladder` at `δ = 0`). -/
theorem uniform_ladder (s : ℕ → ℕ) (L : ℕ) (hs : Lad s) (lab : ℕ → Bool) :
    Uniform ((paths s 0 L).image (Bset lab L)) := by
  intro R
  dsimp only
  set Fp := (paths s 0 L).filter (fun b => Disjoint R (Bset lab L b)) with hFp
  have himg : ((paths s 0 L).image (Bset lab L)).filter (fun B => Disjoint R B) =
      Fp.image (Bset lab L) := by
    ext B
    simp only [hFp, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hd⟩
      exact ⟨b, ⟨hb, hd⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hd⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, hd⟩
  have sub : Fp ⊆ paths s 0 L := filter_subset _ _
  have inj : Set.InjOn (Bset lab L) ↑Fp := (bset_inj lab).mono (by simpa using sub)
  rw [himg, card_image_of_injOn inj, sum_image inj]
  have hP : LadFam Fp := ladFam_pin lab L R _ ⟨s, L, id, hs, strictMono_id, by
    rw [show (image (id : ℕ → ℕ)) = id from funext fun b => image_id, image_id]⟩
  have hU : ∀ b ∈ Fp, b ⊆ range (L+1) := by
    intro b hb x hx
    have := ((mem_paths.mp (sub hb)).mem_Icc hx).2
    exact mem_range.mpr (by omega)
  have bd := minority_fam hP (range (L+1)) hU
  unfold Bound at bd
  have key : ∑ x ∈ range (L+1), mc Fp x ≤
      ∑ x ∈ range (L+1), ((Fp.filter (fun b => x ∈ Bset lab L b)).card : ℝ) := by
    apply sum_le_sum
    intro x hx
    by_cases hi : 0 < x ∧ x < L
    · have hcnt := card_ev_add Fp x true
      simp only [Bool.not_true] at hcnt
      have hc' : ((ev Fp x true).card : ℝ) + (ev Fp x false).card = Fp.card := by
        exact_mod_cast hcnt
      unfold mc cnt
      cases hl : lab x
      · have e : Fp.filter (fun b => x ∈ Bset lab L b) = ev Fp x false := by
          ext b
          rw [mem_filter, mem_ev]
          simp only [Bset, mem_filter, mem_Ioo, hi, true_and, hl]
          by_cases a : x ∈ b <;> simp [a]
        rw [e]
        exact (min_le_right _ _).trans (by linarith)
      · have e : Fp.filter (fun b => x ∈ Bset lab L b) = ev Fp x true := by
          ext b
          rw [mem_filter, mem_ev]
          simp only [Bset, mem_filter, mem_Ioo, hi, true_and, hl]
          by_cases a : x ∈ b <;> simp [a]
        rw [e]
        exact min_le_left _ _
    · have hend : x = 0 ∨ x = L := by
        have := mem_range.mp hx
        omega
      have z : mc Fp x = 0 := by
        apply mc_const
        left
        intro b hb
        have p := mem_paths.mp (sub hb)
        rcases hend with e | e
        · rw [e]
          exact p.2.1
        · rw [e]
          exact p.2.2.1
      rw [z]
      exact Nat.cast_nonneg _
  have dc := double_count Fp (range (L+1)) (Bset lab L) (by
    intro b _ x hx
    simp only [Bset, mem_filter, mem_Ioo] at hx
    exact mem_range.mpr (by omega))
  have dc' : ∑ x ∈ range (L+1), ((Fp.filter (fun b => x ∈ Bset lab L b)).card : ℝ) =
      ∑ b ∈ Fp, ((Bset lab L b).card : ℝ) := by exact_mod_cast dc
  have := mul_le_mul_of_nonneg_left key Cpos.le
  rw [dc'] at this
  linarith

/-- **Weighted ladders**: `P log P ≤ C Σ_paths w^K K`, `K` = number of B choices,
    `P = Σ_paths w^K`. At `w = e^{-δ}` this is `H ≤ (C + δ) E K`. -/
theorem weighted_ladder (s : ℕ → ℕ) (L : ℕ) (hs : Lad s) (lab : ℕ → Bool)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    let W := (paths s 0 L).image (Bset lab L)
    let P := ∑ B ∈ W, w^B.card
    P * log P ≤ C * ∑ B ∈ W, w^B.card * B.card :=
  weight (uniform_ladder s L hs lab) hw hw'

end SharpT

namespace SharpT
open Finset

/-- Non-vacuity: the ladder with steps `min j 2` has two paths from rung 2
    (`{2,1,0}` and `{2,0}`), so the lemmas above apply to a genuinely random case. -/
example : (paths (fun j => min j 2) 0 2).card = 2 := by
  have h1 : (paths (fun j => min j 2) 0 1).card = 1 := by
    rw [card_top (by norm_num), sum_range_one, paths_self]
    simp
  rw [card_top (by norm_num), sum_range_succ, sum_range_one, paths_self, h1]
  simp

example : 0 < (paths (fun j => min j 2) 0 2).card ∧ Lad (fun j => min j 2) :=
  ⟨by
    have h1 : (paths (fun j => min j 2) 0 1).card = 1 := by
      rw [card_top (by norm_num), sum_range_one, paths_self]
      simp
    rw [card_top (by norm_num), sum_range_succ, sum_range_one, paths_self, h1]
    simp,
   fun j => min_le_left _ _⟩

end SharpT
