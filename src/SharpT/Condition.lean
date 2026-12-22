import SharpT.Paths

/-! Conditioning a ladder on one rung gives a ladder again: requiring a visit truncates
    the steps above it, forbidding a visit deletes the rung and renumbers the rest. -/
namespace SharpT
open Finset

/-- Steps never jump below rung 0. Step `0` marks a dead rung. -/
def Lad (s : ℕ → ℕ) : Prop := ∀ j, s j ≤ j

variable {s : ℕ → ℕ}

/-- Transport of paths along an order embedding of the rungs. -/
lemma isPath_image {s' : ℕ → ℕ} {e : ℕ → ℕ} (he : StrictMono e) {β t : ℕ} {b : Finset ℕ}
    (hjump : ∀ j k, k < j → j ≤ t → (e j ≤ e k + s (e j) ↔ j ≤ k + s' j)) :
    IsPath s' β t b ↔ IsPath s (e β) (e t) (b.image e) := by
  constructor
  · rintro ⟨hs, hβ, ht, hn⟩
    refine ⟨?_, mem_image_of_mem _ hβ, mem_image_of_mem _ ht, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := Finset.mem_Icc.mp (hs hy)
      exact Finset.mem_Icc.mpr ⟨he.monotone this.1, he.monotone this.2⟩
    · intro x hx hβx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hβj : β < j := he.lt_iff_lt.mp hβx
      obtain ⟨k, hk, hkj, hjump', hbetw⟩ := hn j hj hβj
      refine ⟨e k, mem_image_of_mem _ hk, he hkj,
        (hjump j k hkj (Finset.mem_Icc.mp (hs hj)).2).mpr hjump', ?_⟩
      intro m hm hkm
      obtain ⟨m', hm', rfl⟩ := mem_image.mp hm
      exact he.monotone (hbetw m' hm' (he.lt_iff_lt.mp hkm))
  · rintro ⟨hs, hβ, ht, hn⟩
    have back : ∀ {y}, e y ∈ b.image e → y ∈ b := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := mem_image.mp hy
      rw [← he.injective hzy]
      exact hz
    refine ⟨?_, back hβ, back ht, ?_⟩
    · intro y hy
      have := Finset.mem_Icc.mp (hs (mem_image_of_mem _ hy))
      exact Finset.mem_Icc.mpr ⟨he.le_iff_le.mp this.1, he.le_iff_le.mp this.2⟩
    · intro j hj hβj
      have hjt : j ≤ t := he.le_iff_le.mp (Finset.mem_Icc.mp (hs (mem_image_of_mem _ hj))).2
      obtain ⟨x, hx, hxj, hjump', hbetw⟩ := hn (e j) (mem_image_of_mem _ hj) (he hβj)
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkj : k < j := he.lt_iff_lt.mp hxj
      refine ⟨k, hk, hkj, (hjump j k hkj hjt).mp hjump', ?_⟩
      intro m hm hkm
      exact he.le_iff_le.mp (hbetw (e m) (mem_image_of_mem _ hm) (he hkm))

/-! ### Requiring a visit -/

/-- Steps after requiring a visit to `x`: nothing may jump over `x`. -/
def visitS (s : ℕ → ℕ) (x : ℕ) (j : ℕ) : ℕ := if x < j then min (s j) (j - x) else s j

lemma lad_visit (h : Lad s) (x : ℕ) : Lad (visitS s x) := by
  intro j
  have := h j
  unfold visitS
  split_ifs <;> omega

lemma visit_paths {x L : ℕ} (hxL : x ≤ L) :
    (paths s 0 L).filter (x ∈ ·) = paths (visitS s x) 0 L := by
  ext b
  rw [mem_filter, mem_paths, mem_paths]
  constructor
  · rintro ⟨⟨hs, h0, hL, hn⟩, hx⟩
    refine ⟨hs, h0, hL, ?_⟩
    intro j hj h0j
    obtain ⟨k, hk, hkj, hjump, hbetw⟩ := hn j hj h0j
    refine ⟨k, hk, hkj, ?_, hbetw⟩
    unfold visitS
    split_ifs with hxj
    · have hxk : x ≤ k := by
        by_contra hc
        have := hbetw x hx (by omega)
        omega
      omega
    · exact hjump
  · rintro ⟨hs, h0, hL, hn⟩
    have path : IsPath s 0 L b := by
      refine ⟨hs, h0, hL, ?_⟩
      intro j hj h0j
      obtain ⟨k, hk, hkj, hjump, hbetw⟩ := hn j hj h0j
      refine ⟨k, hk, hkj, ?_, hbetw⟩
      unfold visitS at hjump
      split_ifs at hjump <;> omega
    refine ⟨path, ?_⟩
    by_contra hx
    have hne : (b.filter (x < ·)).Nonempty := by
      refine ⟨L, mem_filter.mpr ⟨hL, ?_⟩⟩
      rcases Nat.lt_or_ge x L with h | h
      · exact h
      · exact absurd (show x = L by omega ▸ hL) hx
    obtain ⟨j, hjmem, hmin⟩ : ∃ j, (j ∈ b ∧ x < j) ∧ ∀ m ∈ b, x < m → j ≤ m :=
      ⟨_, mem_filter.mp (min'_mem _ hne),
        fun m hm hxm => min'_le _ m (mem_filter.mpr ⟨hm, hxm⟩)⟩
    obtain ⟨k, hk, hkj, hjump, -⟩ := hn j hjmem.1 (by omega)
    unfold visitS at hjump
    rw [if_pos hjmem.2] at hjump
    have hxk : x ≤ k := by omega
    rcases Nat.lt_or_ge x k with h | h
    · have := hmin k hk h
      omega
    · have e : k = x := by omega
      rw [e] at hk
      exact hx hk

/-! ### Forbidding a visit -/

/-- Renumbering that skips rung `x`. -/
def skipE (x : ℕ) (k : ℕ) : ℕ := if k < x then k else k + 1

/-- Steps after deleting rung `x` and renumbering. -/
def skipS (s : ℕ → ℕ) (x : ℕ) (j : ℕ) : ℕ :=
  if j < x then s j else if j + 1 ≤ x + s (j+1) then s (j+1) - 1 else s (j+1)

lemma skipE_strictMono (x : ℕ) : StrictMono (skipE x) := by
  intro a b hab
  unfold skipE
  split_ifs <;> omega

lemma lad_skip (h : Lad s) (x : ℕ) : Lad (skipS s x) := by
  intro j
  have h1 := h j
  have h2 := h (j+1)
  unfold skipS
  split_ifs <;> omega

lemma skip_jump (x : ℕ) :
    ∀ j k, k < j → j ≤ (j:ℕ) →
      (skipE x j ≤ skipE x k + s (skipE x j) ↔ j ≤ k + skipS s x j) := by
  intro j k hkj _
  unfold skipE skipS
  split_ifs <;> omega

lemma skip_paths {x L : ℕ} (hx0 : 0 < x) (hxL : x < L) :
    (paths s 0 L).filter (x ∉ ·) =
      (paths (skipS s x) 0 (L-1)).image (fun b => b.image (skipE x)) := by
  have he := skipE_strictMono x
  have e0 : skipE x 0 = 0 := by unfold skipE; rw [if_pos hx0]
  have eL : skipE x (L-1) = L := by unfold skipE; rw [if_neg (by omega)]; omega
  have key : ∀ b' : Finset ℕ, IsPath (skipS s x) 0 (L-1) b' ↔
      IsPath s 0 L (b'.image (skipE x)) := by
    intro b'
    rw [isPath_image he (fun j k hkj _ => skip_jump (s := s) x j k hkj le_rfl), e0, eL]
  ext b
  rw [mem_filter, mem_paths, mem_image]
  constructor
  · rintro ⟨hb, hx⟩
    let g : ℕ → ℕ := fun y => if y < x then y else y - 1
    refine ⟨b.image g, ?_, ?_⟩
    · have eq : (b.image g).image (skipE x) = b := by
        rw [image_image]
        conv_rhs => rw [← image_id (s := b)]
        apply image_congr
        intro y hy
        have hyx : y ≠ x := fun h => hx (h ▸ hy)
        simp only [Function.comp, g, id, skipE]
        split_ifs <;> omega
      rw [mem_paths, key, eq]
      exact hb
    · rw [image_image]
      conv_rhs => rw [← image_id (s := b)]
      apply image_congr
      intro y hy
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp only [Function.comp, g, id, skipE]
      split_ifs <;> omega
  · rintro ⟨b', hb', rfl⟩
    refine ⟨(key b').mp (mem_paths.mp hb'), ?_⟩
    intro hx
    obtain ⟨y, -, hy⟩ := mem_image.mp hx
    unfold skipE at hy
    split_ifs at hy <;> omega

/-! ### Dead rungs and a forced top -/

lemma dead_not_mem {y β L : ℕ} (hy : s y = 0) (hβy : β < y) {b : Finset ℕ}
    (h : IsPath s β L b) : y ∉ b := by
  intro hyb
  obtain ⟨k, -, hky, hjump, -⟩ := h.2.2.2 y hyb hβy
  omega

lemma dead_paths {y L : ℕ} (hy : s y = 0) (hy0 : 0 < y) :
    (paths s 0 L).filter (y ∉ ·) = paths s 0 L := by
  apply filter_true_of_mem
  intro b hb
  exact dead_not_mem hy hy0 (mem_paths.mp hb)

lemma dead_top {L : ℕ} (hL : s L = 0) (hL0 : 0 < L) : paths s 0 L = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro b hb
  have h := mem_paths.mp hb
  exact dead_not_mem hL hL0 h h.2.2.1

lemma forced_top {L : ℕ} (hL : s L = 1) (hL0 : 0 < L) :
    paths s 0 L = (paths s 0 (L-1)).image (insert L) := by
  ext b
  rw [mem_paths, top_iff hL0, mem_image]
  constructor
  · rintro ⟨k, -, hkL, hjump, b', hb', rfl⟩
    have : k = L - 1 := by omega
    subst this
    exact ⟨b', mem_paths.mpr hb', rfl⟩
  · rintro ⟨b', hb', rfl⟩
    exact ⟨L-1, Nat.zero_le _, by omega, by omega, b', mem_paths.mp hb', rfl⟩

end SharpT
