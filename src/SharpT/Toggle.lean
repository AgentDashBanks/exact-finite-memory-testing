import SharpT.Weighted

/-! Local moves on ladder paths. The three alternatives are independent of weights. -/
namespace SharpT.Reciprocal
open Finset
abbrev Lab := ℕ → Bool
def Adj (i : ℕ) (b d : Finset ℕ) := ∀ l, l ≠ i → (l ∈ b ↔ l ∈ d)
def Move (F : Fam) (i : ℕ) (e : Bool) :=
  ∀ b ∈ F, ∃ d ∈ ev F i e, Adj i b d

def Moves (F : Fam) := ∀ f : Lab,
  (∃ i, Move F i (f i)) ∨
  (∃ i j, Disjoint (ev F i (f i)) (ev F j (f j)) ∧ Move (ev F j (!f j)) i (f i)) ∨
  (∃ i j k, Move (ev F j (!f j)) i (f i) ∧ Move (ev F k (!f k)) i (f i) ∧
    Move (ev (ev F k (!f k)) i (f i)) j (f j))

lemma moves_image {G : Fam} {φ : Finset ℕ → Finset ℕ} {ψ : ℕ → ℕ}
    (inj : Set.InjOn φ G) (hc : ∀ b ∈ G, ∀ x, ψ x ∈ φ b ↔ x ∈ b)
    (ha : ∀ b ∈ G, ∀ d ∈ G, ∀ i, Adj i b d → Adj (ψ i) (φ b) (φ d))
    (h : Moves G) : Moves (G.image φ) := by
  have liftM : ∀ {F : Fam}, F ⊆ G → ∀ {i e}, Move F i e → Move (F.image φ) (ψ i) e := by
    intro F sub i e m b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨d,hd,ad⟩ := m u hu
    rw [ev_image (ψ := ψ) (fun t ht => hc t (sub ht))]
    exact ⟨_,mem_image_of_mem _ hd,ha u (sub hu) d (sub (ev_subset _ _ _ hd)) i ad⟩
  intro f
  rcases h (fun i => f (ψ i)) with ⟨i,m⟩ | ⟨i,j,dis,m⟩ | ⟨i,j,k,m,n,p⟩
  · exact Or.inl ⟨ψ i,liftM Subset.rfl m⟩
  · refine Or.inr (Or.inl ⟨ψ i,ψ j,?_,?_⟩)
    · rw [ev_image hc,ev_image hc]
      apply disjoint_left.mpr
      intro d hd he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
      obtain ⟨v,hv,eq⟩ := mem_image.mp he
      have e : v = u := inj (ev_subset _ _ _ hv) (ev_subset _ _ _ hu) eq
      subst v
      exact disjoint_left.mp dis hu hv
    · rw [ev_image hc]
      exact liftM (ev_subset _ _ _) m
  · refine Or.inr (Or.inr ⟨ψ i,ψ j,ψ k,?_,?_,?_⟩)
    · rw [ev_image hc]
      exact liftM (ev_subset _ _ _) m
    · rw [ev_image hc]
      exact liftM (ev_subset _ _ _) n
    · rw [ev_image hc,ev_image (ψ := ψ) (fun t ht => hc t (ev_subset _ _ _ ht))]
      exact liftM ((ev_subset _ _ _).trans (ev_subset _ _ _)) p

lemma adj_map {f : ℕ → ℕ} {G : Fam} :
    ∀ b ∈ G, ∀ d ∈ G, ∀ i, Adj i b d → Adj (f i) (b.image f) (d.image f) := by
  intro b _ d _ i a l ne
  simp only [mem_image]
  exact ⟨fun ⟨u,h,e⟩ => ⟨u,(a u (by rintro rfl; exact ne e.symm)).mp h,e⟩,
    fun ⟨u,h,e⟩ => ⟨u,(a u (by rintro rfl; exact ne e.symm)).mpr h,e⟩⟩

variable {s : ℕ → ℕ} {L i k : ℕ} {b : Finset ℕ}

lemma path_make (sub : b ⊆ Icc 0 L) (bot : 0 ∈ b) (top : L ∈ b)
    (step : ∀ j ∈ b, 0 < j → ∃ k ∈ b, k < j ∧ j ≤ k + s j) : b ∈ paths s 0 L := by
  refine mem_paths.mpr ⟨sub,bot,top,?_⟩
  intro j hj h
  obtain ⟨k,hk,lt,r⟩ := step j hj h
  let u := b.filter (· < j)
  have km : k ∈ u := mem_filter.mpr ⟨hk,lt⟩
  have hn : u.Nonempty := ⟨_,km⟩
  obtain ⟨hm,ml⟩ := mem_filter.mp (u.max'_mem hn)
  refine ⟨_,hm,ml,r.trans (Nat.add_le_add_right (le_max' _ _ km) _),?_⟩
  intro v hv gt
  exact le_of_not_gt fun lt' => (not_le.mpr gt) (le_max' u v (mem_filter.mpr ⟨hv,lt'⟩))

lemma add_step (hb : b ∈ paths s 0 L) (hi : i ≤ L) (hk : k ∈ b)
    (lt : k < i) (r : i ≤ k+s i) : insert i b ∈ paths s 0 L := by
  obtain ⟨sub,bot,top,step⟩ := mem_paths.mp hb
  refine path_make (insert_subset (mem_Icc.mpr ⟨Nat.zero_le _,hi⟩) sub)
    (mem_insert_of_mem bot) (mem_insert_of_mem top) ?_
  intro j hj h
  rcases mem_insert.mp hj with rfl | hj
  · exact ⟨k,mem_insert_of_mem hk,lt,r⟩
  obtain ⟨u,hu,le,re,_⟩ := step j hj h
  exact ⟨_,mem_insert_of_mem hu,le,re⟩

lemma del_step {m : ℕ} (hb : b ∈ paths s 0 L) (hk : k ∈ b)
    (lt : k < i) (hi : i < m) (hm : m ∈ b)
    (gap : ∀ j ∈ b, i < j → m ≤ j) (r : m ≤ k+s m) : b.erase i ∈ paths s 0 L := by
  have ml := ((mem_paths.mp hb).mem_Icc hm).2
  obtain ⟨sub,bot,top,step⟩ := mem_paths.mp hb
  refine path_make ((erase_subset _ _).trans sub) (mem_erase.mpr ⟨by omega,bot⟩)
    (mem_erase.mpr ⟨by omega,top⟩) ?_
  intro j hj h
  obtain ⟨u,hu,le,re,adj⟩ := step j (mem_erase.mp hj).2 h
  by_cases e : u = i
  · subst u
    have e := le_antisymm (adj m hm hi) (gap j (mem_erase.mp hj).2 le)
    subst j
    exact ⟨k,mem_erase.mpr ⟨by omega,hk⟩,by omega,r⟩
  exact ⟨_,mem_erase.mpr ⟨e,hu⟩,le,re⟩

lemma add_move (hi : i ≤ L) (lt : k < i) (r : i ≤ k+s i) :
    Move (ev (paths s 0 L) k true) i true := by
  intro b hb
  obtain ⟨h,hk⟩ := mem_ev.mp hb
  refine ⟨insert i b,mem_ev.mpr ⟨mem_ev.mpr ⟨add_step h hi (hk.mpr rfl) lt r,by simp [hk]⟩,
    by simp⟩,?_⟩
  intro l ne
  simp [ne]

lemma erase_move {F : Fam} (h : ∀ b ∈ F, b.erase i ∈ F) : Move F i false := by
  intro b hb
  refine ⟨b.erase i,mem_ev.mpr ⟨h b hb,by simp⟩,?_⟩
  intro l ne
  simp [ne]

lemma force_visit {F : Fam} (h : ∀ b ∈ F, i ∈ b) : Move F i true :=
  fun b hb => ⟨b,mem_ev.mpr ⟨hb,by simp [h b hb]⟩,fun _ _ => Iff.rfl⟩

lemma del_top {j : ℕ} (lt : j < i) (e : L = i+1) (r : L ≤ j+s L) :
    Move (ev (paths s 0 L) j true) i false := by
  apply erase_move
  intro b hb
  obtain ⟨h,hj⟩ := mem_ev.mp hb
  exact mem_ev.mpr ⟨del_step h (hj.mpr rfl) lt (by omega : i < L)
    (mem_paths.mp h).2.2.1 (by intros; omega) r,by simp [hj,lt.ne]⟩

lemma live_moves (hL : 2 ≤ L) (top : 2 ≤ s L)
    (alive : ∀ j, 0 < j → j ≤ L → 1 ≤ s j) : Moves (paths s 0 L) := by
  classical
  intro f
  by_cases low : ∃ i, i < L ∧ f i = true
  · let i := Nat.find low
    obtain ⟨hi,fi⟩ : i < L ∧ f i = true := Nat.find_spec low
    have early : ∀ j, j < i → f j = false := by
      intro j hj
      exact Bool.eq_false_iff.mpr fun h => Nat.find_min low hj ⟨by omega,h⟩
    by_cases zi : i = 0
    · refine Or.inl ⟨i,?_⟩
      rw [fi,zi]
      exact force_visit fun _ h => (mem_paths.mp h).2.1
    have a := alive i (by omega) hi.le
    by_cases oi : i = 1
    · refine Or.inl ⟨i,?_⟩
      rw [fi]
      intro b hb
      refine ⟨insert i b,mem_ev.mpr ⟨add_step hb hi.le (mem_paths.mp hb).2.1
        (by omega) (by omega),by simp⟩,?_⟩
      intro l ne
      simp [ne]
    have fj := early (i-1) (by omega)
    by_cases one : s i = 1
    · refine Or.inr (Or.inl ⟨i,i-1,?_⟩)
      rw [fi,fj,Bool.not_false]
      refine ⟨disjoint_left.mpr ?_,add_move hi.le (by omega) (by omega)⟩
      intro b hb hc
      obtain ⟨h,t⟩ := mem_ev.mp hb
      obtain ⟨u,hu,l,r,_⟩ := (mem_paths.mp h).2.2.2 i (t.mpr rfl) (by omega)
      have eq : i-1 = u := by omega
      exact Bool.false_ne_true ((mem_ev.mp hc).2.mp (eq.symm ▸ hu))
    refine Or.inr (Or.inr ⟨i,i-1,i-2,?_⟩)
    rw [fi,fj,early (i-2) (by omega),Bool.not_false]
    refine ⟨add_move hi.le (by omega) (by omega),add_move hi.le (by omega) (by omega),?_⟩
    apply erase_move
    intro b hb
    simp only [mem_ev,iff_true] at hb ⊢
    exact ⟨⟨del_step hb.1.1 hb.1.2 (by omega) (by omega : i-1 < i) hb.2
      (by intros; omega) (by omega),mem_erase.mpr ⟨by omega,hb.1.2⟩⟩,
      mem_erase.mpr ⟨by omega,hb.2⟩⟩
  push_neg at low
  have off : ∀ i, i < L → f i = false := by
    intro i h
    simpa using low i h
  by_cases two : L = 2
  · refine Or.inl ⟨1,?_⟩
    rw [off 1 (by omega)]
    apply erase_move
    intro b hb
    exact del_step hb (mem_paths.mp hb).2.1 (by omega) (by omega : 1 < L)
      (mem_paths.mp hb).2.2.1 (by intros; omega) (by omega)
  have fi := off (L-1) (by omega)
  have fj := off (L-2) (by omega)
  by_cases twoS : s L = 2
  · refine Or.inr (Or.inl ⟨L-1,L-2,?_⟩)
    rw [fi,fj,Bool.not_false]
    refine ⟨disjoint_left.mpr ?_,del_top (by omega) (by omega) (by omega)⟩
    intro b hb hc
    simp only [mem_ev,Bool.false_eq_true,iff_false] at hb hc
    have h := mem_paths.mp hb.1
    obtain ⟨u,hu,l,r,_⟩ := h.2.2.2 L h.2.2.1 (by omega)
    rcases (show u = L-1 ∨ u = L-2 by omega) with e|e
    · exact hb.2 (e ▸ hu)
    · exact hc.2 (e ▸ hu)
  refine Or.inr (Or.inr ⟨L-1,L-2,L-3,?_⟩)
  rw [fi,fj,off (L-3) (by omega),Bool.not_false]
  refine ⟨del_top (by omega) (by omega) (by omega),del_top (by omega) (by omega) (by omega),?_⟩
  apply erase_move
  intro b hb
  simp only [mem_ev,iff_true,Bool.false_eq_true,iff_false] at hb ⊢
  refine ⟨⟨del_step hb.1.1 hb.1.2 (by omega) (by omega : L-2 < L)
    (mem_paths.mp hb.1.1).2.2.1 ?_ (by omega),mem_erase.mpr ⟨by omega,hb.1.2⟩⟩,
    fun h => hb.2 (mem_erase.mp h).2⟩
  intro j hj lt
  by_contra h
  exact hb.2 ((show j = L-1 by omega) ▸ hj)

theorem moves_ladder : ∀ L (s : ℕ → ℕ), Lad s → 2 ≤ (paths s 0 L).card →
    Moves (paths s 0 L) := by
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
      exact moves_image hφ (ψ := skipE y) (fun b _ x => inj.mem_finset_image) adj_map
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
    refine moves_image hφ hc ?_ (ih (L-1) (by omega) s hs hN)
    intro b hb d hd i adj l ne
    rw [mem_insert,mem_insert]
    by_cases li : l = i
    · have hi : L ≤ i := by unfold skipE at ne; split at ne <;> omega
      have h1 : l ∉ b := fun u => by have := ((mem_paths.mp hb).mem_Icc u).2; omega
      have h2 : l ∉ d := fun u => by have := ((mem_paths.mp hd).mem_Icc u).2; omega
      simp [h1,h2]
    rw [adj l li]
  -- a genuine choice at the top: apply the selection
  have top : 2 ≤ s L := by
    have := dead L L0 le_rfl
    omega
  exact live_moves ((top.trans (hs L))) top (fun j hj h => Nat.one_le_iff_ne_zero.mpr (dead j hj h))

lemma moves_ladFam {F : Fam} (hF : LadFam F) (h2 : 2 ≤ F.card) : Moves F := by
  obtain ⟨s, L, f, hs, hf, rfl⟩ := hF
  have hφ : Set.InjOn (image f) ↑(paths s 0 L) := (image_injective hf.injective).injOn
  rw [card_image_of_injOn hφ] at h2
  exact moves_image hφ (ψ := f) (fun b _ x => hf.injective.mem_finset_image) adj_map
    (moves_ladder L s hs h2)


end SharpT.Reciprocal
