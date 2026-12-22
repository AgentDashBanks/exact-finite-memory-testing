import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! Descent paths of a ladder, as sets of visited rungs, and their exact counting
    recursions. From rung `j` a path may land on any `k < j` with `j ≤ k + s j`. -/
namespace SharpT
open Finset

/-- `b` is a descent path from `t` down to `β`: every visited rung above `β` has a next
    lower visited rung within reach. -/
def IsPath (s : ℕ → ℕ) (β t : ℕ) (b : Finset ℕ) : Prop :=
  b ⊆ Icc β t ∧ β ∈ b ∧ t ∈ b ∧
  ∀ j ∈ b, β < j → ∃ k ∈ b, k < j ∧ j ≤ k + s j ∧ ∀ m ∈ b, k < m → j ≤ m

open Classical in
/-- All descent paths from `t` to `β`. -/
noncomputable def paths (s : ℕ → ℕ) (β t : ℕ) : Finset (Finset ℕ) :=
  (Icc β t).powerset.filter (IsPath s β t)

variable {s : ℕ → ℕ}

lemma mem_paths {β t : ℕ} {b : Finset ℕ} : b ∈ paths s β t ↔ IsPath s β t b := by
  classical
  unfold paths
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma IsPath.mem_Icc {β t : ℕ} {b : Finset ℕ} (h : IsPath s β t b) {x : ℕ} (hx : x ∈ b) :
    β ≤ x ∧ x ≤ t := Finset.mem_Icc.mp (h.1 hx)

lemma isPath_self {β : ℕ} {b : Finset ℕ} : IsPath s β β b ↔ b = {β} := by
  constructor
  · rintro ⟨hs, hb, -, -⟩
    ext x
    simp only [mem_singleton]
    constructor
    · intro hx
      have := Finset.mem_Icc.mp (hs hx)
      omega
    · rintro rfl
      exact hb
  · rintro rfl
    refine ⟨?_, mem_singleton_self _, mem_singleton_self _, ?_⟩
    · intro x hx
      rw [mem_singleton] at hx
      rw [hx]
      exact Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    · intro j hj hlt
      rw [mem_singleton] at hj
      omega

lemma paths_self (β : ℕ) : paths s β β = {{β}} := by
  ext b
  rw [mem_paths, isPath_self, mem_singleton]

lemma isPath_union {β i t : ℕ} {b1 b2 : Finset ℕ} (h1 : IsPath s i t b1)
    (h2 : IsPath s β i b2) : IsPath s β t (b1 ∪ b2) := by
  obtain ⟨s1, i1, t1, n1⟩ := h1
  obtain ⟨s2, β2, i2, n2⟩ := h2
  have hbi : β ≤ i := (Finset.mem_Icc.mp (s2 i2)).1
  have hit : i ≤ t := (Finset.mem_Icc.mp (s1 i1)).2
  refine ⟨?_, mem_union_right _ β2, mem_union_left _ t1, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · have := Finset.mem_Icc.mp (s1 hx)
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · have := Finset.mem_Icc.mp (s2 hx)
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  · intro j hj hβj
    by_cases hij : i < j
    · have hj1 : j ∈ b1 := by
        rcases mem_union.mp hj with h | h
        · exact h
        · have := Finset.mem_Icc.mp (s2 h)
          omega
      obtain ⟨k, hk, hkj, hjump, hbetw⟩ := n1 j hj1 hij
      refine ⟨k, mem_union_left _ hk, hkj, hjump, ?_⟩
      intro m hm hkm
      rcases mem_union.mp hm with h | h
      · exact hbetw m h hkm
      · have := Finset.mem_Icc.mp (s2 h)
        have := Finset.mem_Icc.mp (s1 hk)
        omega
    · have hj2 : j ∈ b2 := by
        rcases mem_union.mp hj with h | h
        · have := Finset.mem_Icc.mp (s1 h)
          have e : j = i := by omega
          rw [e]
          exact i2
        · exact h
      obtain ⟨k, hk, hkj, hjump, hbetw⟩ := n2 j hj2 hβj
      refine ⟨k, mem_union_right _ hk, hkj, hjump, ?_⟩
      intro m hm hkm
      rcases mem_union.mp hm with h | h
      · have := Finset.mem_Icc.mp (s1 h)
        omega
      · exact hbetw m h hkm

lemma isPath_up {β t i : ℕ} {b : Finset ℕ} (h : IsPath s β t b) (hi : i ∈ b) :
    IsPath s i t (b.filter (i ≤ ·)) := by
  obtain ⟨hs, hβ, ht, hn⟩ := h
  have hit : i ≤ t := (Finset.mem_Icc.mp (hs hi)).2
  refine ⟨?_, mem_filter.mpr ⟨hi, le_rfl⟩, mem_filter.mpr ⟨ht, hit⟩, ?_⟩
  · intro x hx
    obtain ⟨hx, hix⟩ := mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨hix, (Finset.mem_Icc.mp (hs hx)).2⟩
  · intro j hj hij
    obtain ⟨hj, -⟩ := mem_filter.mp hj
    have hβj : β < j := by
      have := (Finset.mem_Icc.mp (hs hi)).1
      omega
    obtain ⟨k, hk, hkj, hjump, hbetw⟩ := hn j hj hβj
    have hik : i ≤ k := by
      by_contra hc
      have := hbetw i hi (by omega)
      omega
    refine ⟨k, mem_filter.mpr ⟨hk, hik⟩, hkj, hjump, ?_⟩
    intro m hm hkm
    exact hbetw m (mem_filter.mp hm).1 hkm

lemma isPath_down {β t i : ℕ} {b : Finset ℕ} (h : IsPath s β t b) (hi : i ∈ b) :
    IsPath s β i (b.filter (· ≤ i)) := by
  obtain ⟨hs, hβ, ht, hn⟩ := h
  have hβi : β ≤ i := (Finset.mem_Icc.mp (hs hi)).1
  refine ⟨?_, mem_filter.mpr ⟨hβ, hβi⟩, mem_filter.mpr ⟨hi, le_rfl⟩, ?_⟩
  · intro x hx
    obtain ⟨hx, hxi⟩ := mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1, hxi⟩
  · intro j hj hβj
    obtain ⟨hj, hji⟩ := mem_filter.mp hj
    obtain ⟨k, hk, hkj, hjump, hbetw⟩ := hn j hj hβj
    refine ⟨k, mem_filter.mpr ⟨hk, by omega⟩, hkj, hjump, ?_⟩
    intro m hm hkm
    exact hbetw m (mem_filter.mp hm).1 hkm

lemma split_eq (b : Finset ℕ) (i : ℕ) : b.filter (i ≤ ·) ∪ b.filter (· ≤ i) = b := by
  ext x
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    by_cases hx : i ≤ x
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr ⟨h, by omega⟩

lemma isPath_pair {k t : ℕ} (hkt : k < t) (hjump : t ≤ k + s t) : IsPath s k t {t, k} := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h <;> rw [h] <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj hkj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with h | h
    · rw [h]
      refine ⟨k, by simp, hkt, hjump, ?_⟩
      intro m hm hkm
      simp only [mem_insert, mem_singleton] at hm
      omega
    · omega

/-- Splitting off the top rung. -/
lemma top_iff {β t : ℕ} {b : Finset ℕ} (hβt : β < t) :
    IsPath s β t b ↔
      ∃ k, β ≤ k ∧ k < t ∧ t ≤ k + s t ∧ ∃ b', IsPath s β k b' ∧ b = insert t b' := by
  constructor
  · intro h
    obtain ⟨k, hk, hkt, hjump, hbetw⟩ := h.2.2.2 t h.2.2.1 hβt
    refine ⟨k, (h.mem_Icc hk).1, hkt, hjump, b.filter (· ≤ k), isPath_down h hk, ?_⟩
    ext x
    simp only [mem_insert, mem_filter]
    constructor
    · intro hx
      by_cases hxk : x ≤ k
      · exact Or.inr ⟨hx, hxk⟩
      · left
        have h1 := hbetw x hx (by omega)
        have h2 := (h.mem_Icc hx).2
        omega
    · rintro (h' | ⟨hx, -⟩)
      · rw [h']
        exact h.2.2.1
      · exact hx
  · rintro ⟨k, -, hkt, hjump, b', hb', rfl⟩
    have hk : k ∈ b' := hb'.2.2.1
    have e : ({t, k} : Finset ℕ) ∪ b' = insert t b' := by
      ext x
      simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · right
          rw [h]
          exact hk
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    rw [← e]
    exact isPath_union (isPath_pair hkt hjump) hb'

/-- Splitting off the bottom rung. -/
lemma bot_iff {β t : ℕ} {b : Finset ℕ} (hβt : β < t) :
    IsPath s β t b ↔
      ∃ j, β < j ∧ j ≤ t ∧ j ≤ β + s j ∧ ∃ b', IsPath s j t b' ∧ b = insert β b' := by
  constructor
  · intro h
    have hne : (b.filter (β < ·)).Nonempty := ⟨t, mem_filter.mpr ⟨h.2.2.1, hβt⟩⟩
    obtain ⟨j, hjmem, hmin⟩ : ∃ j, (j ∈ b ∧ β < j) ∧ ∀ m ∈ b, β < m → j ≤ m :=
      ⟨_, mem_filter.mp (min'_mem _ hne),
        fun m hm hβm => min'_le _ m (mem_filter.mpr ⟨hm, hβm⟩)⟩
    obtain ⟨k, hk, hkj, hjump, -⟩ := h.2.2.2 j hjmem.1 hjmem.2
    have hkβ : k = β := by
      have h1 := (h.mem_Icc hk).1
      by_contra hc
      have := hmin k hk (by omega)
      omega
    refine ⟨j, hjmem.2, (h.mem_Icc hjmem.1).2, by rw [← hkβ]; exact hjump,
      b.filter (j ≤ ·), isPath_up h hjmem.1, ?_⟩
    ext x
    simp only [mem_insert, mem_filter]
    constructor
    · intro hx
      by_cases hxj : j ≤ x
      · exact Or.inr ⟨hx, hxj⟩
      · left
        have h1 := (h.mem_Icc hx).1
        by_contra hc
        have := hmin x hx (by omega)
        omega
    · rintro (h' | ⟨hx, -⟩)
      · rw [h']
        exact h.2.1
      · exact hx
  · rintro ⟨j, hβj, -, hjump, b', hb', rfl⟩
    have hj : j ∈ b' := hb'.2.1
    have e : b' ∪ ({j, β} : Finset ℕ) = insert β b' := by
      ext x
      simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inr h
        · right
          rw [h]
          exact hj
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
    rw [← e]
    exact isPath_union hb' (isPath_pair hβj hjump)

lemma insert_cancel {t : ℕ} {x y : Finset ℕ} (hx : t ∉ x) (hy : t ∉ y)
    (h : insert t x = insert t y) : x = y := by
  rw [← erase_insert hx, ← erase_insert hy, h]

/-- Counting by the top rung's landing place. -/
lemma card_top {β t : ℕ} (hβt : β < t) :
    (paths s β t).card =
      ∑ k ∈ range t, if β ≤ k ∧ t ≤ k + s t then (paths s β k).card else 0 := by
  classical
  have e : paths s β t = ((range t).filter (fun k => β ≤ k ∧ t ≤ k + s t)).biUnion
      (fun k => (paths s β k).image (insert t)) := by
    ext b
    simp only [mem_paths, top_iff hβt, mem_biUnion, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨k, h1, h2, h3, b', hb', rfl⟩
      exact ⟨k, ⟨h2, h1, h3⟩, b', hb', rfl⟩
    · rintro ⟨k, ⟨h2, h1, h3⟩, b', hb', rfl⟩
      exact ⟨k, h1, h2, h3, b', hb', rfl⟩
  have notin : ∀ k < t, ∀ b' ∈ paths s β k, t ∉ b' := by
    intro k hk b' hb' ht
    have := (mem_paths.mp hb').mem_Icc ht
    omega
  rw [e, card_biUnion, ← sum_filter]
  · apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp (mem_filter.mp hk).1
    apply card_image_of_injOn
    intro x hx y hy hxy
    exact insert_cancel (notin k hk' x hx) (notin k hk' y hy) hxy
  · intro k1 hk1 k2 hk2 hne
    have hk1' := mem_range.mp (mem_filter.mp hk1).1
    have hk2' := mem_range.mp (mem_filter.mp hk2).1
    rw [Function.onFun, disjoint_left]
    intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb1
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hb2
    have exy := insert_cancel (notin k2 hk2' y hy) (notin k1 hk1' x hx) hxy
    have a := (mem_paths.mp hx).2.2.1
    have c := (mem_paths.mp hy).2.2.1
    rw [exy] at c
    have := (mem_paths.mp hx).mem_Icc c
    rw [← exy] at a
    have := (mem_paths.mp hy).mem_Icc a
    omega

/-- Counting by the bottom rung's departure place. -/
lemma card_bot {β t : ℕ} (hβt : β < t) :
    (paths s β t).card =
      ∑ j ∈ range (t+1), if β < j ∧ j ≤ β + s j then (paths s j t).card else 0 := by
  classical
  have e : paths s β t = ((range (t+1)).filter (fun j => β < j ∧ j ≤ β + s j)).biUnion
      (fun j => (paths s j t).image (insert β)) := by
    ext b
    simp only [mem_paths, bot_iff hβt, mem_biUnion, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨j, h1, h2, h3, b', hb', rfl⟩
      exact ⟨j, ⟨by omega, h1, h3⟩, b', hb', rfl⟩
    · rintro ⟨j, ⟨h2, h1, h3⟩, b', hb', rfl⟩
      exact ⟨j, h1, by omega, h3, b', hb', rfl⟩
  have notin : ∀ j, β < j → ∀ b' ∈ paths s j t, β ∉ b' := by
    intro j hj b' hb' hβ
    have := (mem_paths.mp hb').mem_Icc hβ
    omega
  rw [e, card_biUnion, ← sum_filter]
  · apply sum_congr rfl
    intro j hj
    have hj' := (mem_filter.mp hj).2.1
    apply card_image_of_injOn
    intro x hx y hy hxy
    exact insert_cancel (notin j hj' x hx) (notin j hj' y hy) hxy
  · intro j1 hj1 j2 hj2 hne
    have hj1' := (mem_filter.mp hj1).2.1
    have hj2' := (mem_filter.mp hj2).2.1
    rw [Function.onFun, disjoint_left]
    intro b hb1 hb2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb1
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hb2
    have exy := insert_cancel (notin j2 hj2' y hy) (notin j1 hj1' x hx) hxy
    have a := (mem_paths.mp hx).2.1
    have c := (mem_paths.mp hy).2.1
    rw [exy] at c
    have := (mem_paths.mp hx).mem_Icc c
    rw [← exy] at a
    have := (mem_paths.mp hy).mem_Icc a
    omega

/-- Paths through rung `i` = (prefixes down to `i`) × (suffixes from `i`). -/
lemma card_mid {β i t : ℕ} :
    ((paths s β t).filter (i ∈ ·)).card = (paths s i t).card * (paths s β i).card := by
  classical
  rw [← card_product]
  symm
  apply card_nbij' (fun p => p.1 ∪ p.2) (fun b => (b.filter (i ≤ ·), b.filter (· ≤ i)))
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have h1 := mem_paths.mp h1
    have h2 := mem_paths.mp h2
    exact mem_filter.mpr ⟨mem_paths.mpr (isPath_union h1 h2), mem_union_left _ h1.2.1⟩
  · intro b hb
    obtain ⟨hb, hi⟩ := mem_filter.mp hb
    have hb := mem_paths.mp hb
    exact mem_product.mpr ⟨mem_paths.mpr (isPath_up hb hi), mem_paths.mpr (isPath_down hb hi)⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have h1 := mem_paths.mp h1
    have h2 := mem_paths.mp h2
    ext1
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hix⟩
        · exact hx
        · have := h2.mem_Icc hx
          have e : x = i := by omega
          rw [e]
          exact h1.2.1
      · intro hx
        exact ⟨Or.inl hx, (h1.mem_Icc hx).1⟩
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxi⟩
        · have := h1.mem_Icc hx
          have e : x = i := by omega
          rw [e]
          exact h2.2.2.1
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, (h2.mem_Icc hx).2⟩
  · intro b _
    exact split_eq b i

end SharpT
