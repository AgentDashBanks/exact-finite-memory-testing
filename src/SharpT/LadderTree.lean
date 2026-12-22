import SharpT.Walks

/-! The last step of the proof of Theorem `thm:Tsharp`: when every vertex lies on a
    shortest walk `t = x 0, …, x L = m`, relabel the vertices `0, …, L`; then trees rooted at
    `0` are exactly the descent paths of the ladder on `0, …, L+1`, each label going to the
    visit or skip option of its rung. -/
noncomputable section
namespace SharpT
open Finset

namespace Graph

lemma step_mem (G : Graph) {t u : ℕ} (S : Finset ℕ) (ht : t ∈ G.V) (hu : u ∈ G.V) :
    G.step t S u ∈ G.V := by
  unfold step
  split_ifs
  · exact ht
  · exact G.hb u hu
  · exact G.ha u hu

/-! ### Relabelling -/

def idx (x : ℕ → ℕ) (L : ℕ) (y : ℕ) : ℕ := Function.invFunOn x (↑(range (L+1)) : Set ℕ) y

lemma idx_spec {G : Graph} {x : ℕ → ℕ} {L : ℕ} (hV : G.V = (range (L+1)).image x)
    {y : ℕ} (hy : y ∈ G.V) : idx x L y < L+1 ∧ x (idx x L y) = y := by
  rw [hV, mem_image] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  have h : ∃ a ∈ (↑(range (L+1)) : Set ℕ), x a = x i := ⟨i, hi, rfl⟩
  exact ⟨mem_range.mp (Function.invFunOn_mem h), Function.invFunOn_eq h⟩

lemma idx_x {x : ℕ → ℕ} {L : ℕ} (hx : Set.InjOn x ↑(range (L+1))) {i : ℕ} (hi : i < L+1) :
    idx x L (x i) = i :=
  hx.leftInvOn_invFunOn (mem_coe.mpr (mem_range.mpr hi))

lemma x_mem {G : Graph} {x : ℕ → ℕ} {L : ℕ} (hV : G.V = (range (L+1)).image x) {i : ℕ}
    (hi : i < L+1) : x i ∈ G.V := by
  rw [hV]
  exact mem_image_of_mem x (mem_range.mpr hi)

/-- The same graph with vertex `x i` renamed `i`. -/
def relabel (G : Graph) (x : ℕ → ℕ) (L : ℕ) (hV : G.V = (range (L+1)).image x) : Graph where
  V := range (L+1)
  a := fun i => idx x L (G.a (x i))
  b := fun i => idx x L (G.b (x i))
  ha := fun i hi => mem_range.mpr (idx_spec hV (G.ha _ (x_mem hV (mem_range.mp hi)))).1
  hb := fun i hi => mem_range.mpr (idx_spec hV (G.hb _ (x_mem hV (mem_range.mp hi)))).1

section relabel
variable {G : Graph} {x : ℕ → ℕ} {L : ℕ} (hV : G.V = (range (L+1)).image x)
  (hx : Set.InjOn x ↑(range (L+1)))
include hV hx

lemma relabel_step {r : ℕ} (hr : r < L+1) {S : Finset ℕ} (hS : S ⊆ range (L+1)) {i : ℕ}
    (hi : i < L+1) :
    G.step (x r) (S.image x) (x i) = x ((G.relabel x L hV).step r S i) := by
  unfold step relabel
  dsimp only
  by_cases h : i = r
  · subst h
    simp
  · have h1 : x i ≠ x r := fun e =>
      h (hx (mem_coe.mpr (mem_range.mpr hi)) (mem_coe.mpr (mem_range.mpr hr)) e)
    rw [if_neg h1, if_neg h]
    have h2 : x i ∈ S.image x ↔ i ∈ S := by
      constructor
      · intro hm
        obtain ⟨j, hj, e⟩ := mem_image.mp hm
        rwa [← hx (mem_coe.mpr (hS hj)) (mem_coe.mpr (mem_range.mpr hi)) e]
      · exact fun hm => mem_image_of_mem x hm
    by_cases h3 : i ∈ S
    · rw [if_pos (h2.mpr h3), if_pos h3, (idx_spec hV (G.hb _ (x_mem hV hi))).2]
    · rw [if_neg (fun h' => h3 (h2.mp h')), if_neg h3, (idx_spec hV (G.ha _ (x_mem hV hi))).2]

lemma isTree_relabel {r : ℕ} (hr : r < L+1) {S : Finset ℕ} (hS : S ⊆ range (L+1)) :
    (G.relabel x L hV).IsTree r S ↔ G.IsTree (x r) (S.image x) := by
  set H := G.relabel x L hV
  have hrV : r ∈ H.V := mem_range.mpr hr
  constructor
  · intro h u hu
    have hu' := hu
    rw [hV, mem_image] at hu'
    obtain ⟨i, hi, rfl⟩ := hu'
    have key : ∀ j, Reach (H.step r S) r j → j < L+1 →
        Reach (G.step (x r) (S.image x)) (x r) (x j) := by
      intro j hj
      induction hj with
      | here => exact fun _ => Reach.here
      | @next j _ ih =>
        intro hjL
        apply Reach.next
        rw [relabel_step hV hx hr hS hjL]
        exact ih (mem_range.mp (H.step_mem S hrV (mem_range.mpr hjL)))
    exact key i (h i hi) (mem_range.mp hi)
  · intro h i hi
    have key : ∀ u, Reach (G.step (x r) (S.image x)) (x r) u → ∀ j, j < L+1 → x j = u →
        Reach (H.step r S) r j := by
      intro u hu
      induction hu with
      | here =>
        intro j hj e
        rw [hx (mem_coe.mpr (mem_range.mpr hj)) (mem_coe.mpr (mem_range.mpr hr)) e]
        exact Reach.here
      | @next u _ ih =>
        intro j hj e
        apply Reach.next
        apply ih _ (mem_range.mp (H.step_mem S hrV (mem_range.mpr hj)))
        rw [← relabel_step hV hx hr hS hj, e]
    exact key _ (h (x i) (x_mem hV (mem_range.mp hi))) i (mem_range.mp hi) rfl

lemma image_x_injOn {r : ℕ} : Set.InjOn (image x) ↑((G.relabel x L hV).trees r) := by
  intro S1 h1 S2 h2 e
  have s1 : S1 ⊆ range (L+1) := fun i hi => mem_of_mem_erase ((mem_trees.mp h1).1 hi)
  have s2 : S2 ⊆ range (L+1) := fun i hi => mem_of_mem_erase ((mem_trees.mp h2).1 hi)
  have back : ∀ S ⊆ range (L+1), (S.image x).image (idx x L) = S := by
    intro S hS
    rw [image_image]
    conv_rhs => rw [← image_id (s := S)]
    apply image_congr
    intro i hi
    exact idx_x hx (mem_range.mp (hS hi))
  rw [← back S1 s1, ← back S2 s2, e]

lemma trees_relabel {r : ℕ} (hr : r < L+1) :
    G.trees (x r) = ((G.relabel x L hV).trees r).image (image x) := by
  ext S
  rw [mem_image]
  constructor
  · intro hS
    obtain ⟨hsub, htree⟩ := mem_trees.mp hS
    refine ⟨S.image (idx x L), mem_trees.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
      have hyV := mem_of_mem_erase (hsub hy)
      have hyr := ne_of_mem_erase (hsub hy)
      obtain ⟨h1, h2⟩ := idx_spec hV hyV
      refine mem_erase.mpr ⟨fun e => hyr ?_, mem_range.mpr h1⟩
      rw [← h2, e]
    · have e : (S.image (idx x L)).image x = S := by
        rw [image_image]
        conv_rhs => rw [← image_id (s := S)]
        apply image_congr
        intro y hy
        exact (idx_spec hV (mem_of_mem_erase (hsub hy))).2
      have hsub' : S.image (idx x L) ⊆ range (L+1) := by
        intro i hi
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (idx_spec hV (mem_of_mem_erase (hsub hy))).1
      rw [isTree_relabel hV hx hr hsub', e]
      exact htree
    · rw [image_image]
      conv_rhs => rw [← image_id (s := S)]
      apply image_congr
      intro y hy
      exact (idx_spec hV (mem_of_mem_erase (hsub hy))).2
  · rintro ⟨S', hS', rfl⟩
    obtain ⟨hsub, htree⟩ := mem_trees.mp hS'
    have hsub' : S' ⊆ range (L+1) := fun i hi => mem_of_mem_erase (hsub hi)
    refine mem_trees.mpr ⟨?_, (isTree_relabel hV hx hr hsub').mp htree⟩
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hir := ne_of_mem_erase (hsub hi)
    have hiL := mem_range.mp (hsub' hi)
    refine mem_erase.mpr ⟨fun e => hir (hx (mem_coe.mpr (mem_range.mpr hiL))
      (mem_coe.mpr (mem_range.mpr hr)) e), x_mem hV hiL⟩

lemma sum_relabel {r : ℕ} (hr : r < L+1) (f : ℕ → ℝ) :
    ∑ S ∈ G.trees (x r), f S.card = ∑ S ∈ (G.relabel x L hV).trees r, f S.card := by
  rw [trees_relabel hV hx hr, sum_image (image_x_injOn hV hx)]
  apply sum_congr rfl
  intro S hS
  have hsub : S ⊆ range (L+1) := fun i hi => mem_of_mem_erase ((mem_trees.mp hS).1 hi)
  rw [card_image_of_injOn (hx.mono (coe_subset.mpr hsub))]

lemma card_relabel {r : ℕ} (hr : r < L+1) :
    (G.trees (x r)).card = ((G.relabel x L hV).trees r).card := by
  rw [trees_relabel hV hx hr, card_image_of_injOn (image_x_injOn hV hx)]

end relabel

/-! ### The ladder of a relabelled path graph -/

/-- Vertices `0..L`; each interior vertex has one arrow to the next vertex and one strictly
    back; vertex `L` has at least one arrow that is not a loop. -/
structure LadderShape (H : Graph) (L : ℕ) : Prop where
  V : H.V = range (L+1)
  pos : 0 < L
  int : ∀ i, 0 < i → i < L → (H.a i = i+1 ∧ H.b i < i) ∨ (H.b i = i+1 ∧ H.a i < i)
  top : H.a L < L ∨ H.b L < L

def ladBack (H : Graph) (L i : ℕ) : ℕ :=
  if i < L then (if H.b i = i+1 then H.a i else H.b i) else (if H.a L < L then H.a L else H.b L)

def ladOth (H : Graph) (L : ℕ) : ℕ := if H.a L < L then H.b L else H.a L

/-- `true` when the backward option of rung `i` is the B label. -/
def ladLab (H : Graph) (L i : ℕ) : Bool :=
  if i < L then decide (H.b i ≠ i+1) else decide (¬ H.a L < L)

def ladS (H : Graph) (L j : ℕ) : ℕ :=
  if 0 < j ∧ j ≤ L then j - ladBack H L j
  else if j = L+1 then (if ladOth H L = L then 1 else L + 1 - ladOth H L) else 0

/-- Rungs of the descent path of a tree: the vertices using their backward option,
    plus the bottom `0` and the extra top rung `L+1`. -/
def rungs (H : Graph) (L : ℕ) (S : Finset ℕ) : Finset ℕ :=
  insert 0 (insert (L+1) ((Icc 1 L).filter (fun i => (i ∈ S ↔ ladLab H L i = true))))

section ladder
variable {H : Graph} {L : ℕ} (sh : H.LadderShape L)
include sh

lemma lad_targets : H.a L ≤ L ∧ H.b L ≤ L := by
  have hL : L ∈ H.V := by rw [sh.V]; exact mem_range.mpr (by omega)
  have a := H.ha L hL
  have b := H.hb L hL
  rw [sh.V, mem_range] at a b
  omega

lemma back_lt {i : ℕ} (h0 : 0 < i) (hi : i ≤ L) : ladBack H L i < i := by
  unfold ladBack
  by_cases hiL : i < L
  · rw [if_pos hiL]
    rcases sh.int i h0 hiL with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [if_neg (by omega)]
      exact hb
    · rw [if_pos hb]
      exact ha
  · have e : i = L := by omega
    subst e
    rw [if_neg hiL]
    split_ifs with h
    · exact h
    · rcases sh.top with h' | h'
      · exact absurd h' h
      · exact h'

lemma oth_le : ladOth H L ≤ L := by
  have := lad_targets sh
  unfold ladOth
  split_ifs <;> omega

lemma ladS_mid {i : ℕ} (h0 : 0 < i) (hi : i ≤ L) : ladS H L i = i - ladBack H L i := by
  unfold ladS
  rw [if_pos ⟨h0, hi⟩]

lemma ladS_top_loop (ho : ladOth H L = L) : ladS H L (L+1) = 1 := by
  unfold ladS
  rw [if_neg (by omega), if_pos rfl, if_pos ho]

lemma ladS_top (ho : ladOth H L ≠ L) : ladS H L (L+1) = L + 1 - ladOth H L := by
  unfold ladS
  rw [if_neg (by omega), if_pos rfl, if_neg ho]

lemma lad_ladS : Lad (ladS H L) := by
  intro j
  unfold ladS
  split_ifs <;> omega

lemma mem_rungs_mid {S : Finset ℕ} {i : ℕ} (h0 : 0 < i) (hi : i ≤ L) :
    i ∈ rungs H L S ↔ (i ∈ S ↔ ladLab H L i = true) := by
  unfold rungs
  rw [mem_insert, mem_insert, mem_filter, Finset.mem_Icc]
  constructor
  · rintro (h | h | ⟨-, h⟩)
    · omega
    · omega
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨⟨h0, hi⟩, h⟩)

lemma rungs_sub (S : Finset ℕ) : rungs H L S ⊆ Icc 0 (L+1) := by
  intro i hi
  unfold rungs at hi
  rw [mem_insert, mem_insert, mem_filter, Finset.mem_Icc] at hi
  rw [Finset.mem_Icc]
  omega

lemma zero_mem_rungs (S : Finset ℕ) : 0 ∈ rungs H L S := mem_insert_self _ _

lemma top_mem_rungs (S : Finset ℕ) : L+1 ∈ rungs H L S :=
  mem_insert_of_mem (mem_insert_self _ _)

lemma step_rungs (S : Finset ℕ) {i : ℕ} (h0 : 0 < i) (hi : i ≤ L) :
    H.step 0 S i = if i ∈ rungs H L S then ladBack H L i else
      (if i < L then i+1 else ladOth H L) := by
  have hm := mem_rungs_mid sh (S := S) h0 hi
  unfold step
  rw [if_neg (by omega)]
  by_cases hiL : i < L
  · rcases sh.int i h0 hiL with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have hlab : ladLab H L i = true := by
        unfold ladLab
        simp [hiL, show H.b i ≠ i+1 by omega]
      have hback : ladBack H L i = H.b i := by
        unfold ladBack
        rw [if_pos hiL, if_neg (by omega)]
      by_cases hS : i ∈ S
      · have hr : i ∈ rungs H L S := hm.mpr (iff_of_true hS hlab)
        rw [if_pos hS, if_pos hr, hback]
      · have hr : i ∉ rungs H L S := fun h => hS ((hm.mp h).mpr hlab)
        rw [if_neg hS, if_neg hr, if_pos hiL, ha]
    · have hlab : ladLab H L i = false := by
        unfold ladLab
        simp [hiL, hb]
      have hback : ladBack H L i = H.a i := by
        unfold ladBack
        rw [if_pos hiL, if_pos hb]
      by_cases hS : i ∈ S
      · have hr : i ∉ rungs H L S := fun h => by
          have := (hm.mp h).mp hS
          rw [hlab] at this
          exact Bool.false_ne_true this
        rw [if_pos hS, if_neg hr, if_pos hiL, hb]
      · have hr : i ∈ rungs H L S := hm.mpr ⟨fun h => absurd h hS, fun h => by
          rw [hlab] at h
          exact absurd h Bool.false_ne_true⟩
        rw [if_neg hS, if_pos hr, hback]
  · have e : i = L := by omega
    subst e
    by_cases haL : H.a i < i
    · have hlab : ladLab H i i = false := by
        unfold ladLab
        simp [haL]
      have hback : ladBack H i i = H.a i := by
        unfold ladBack
        rw [if_neg (lt_irrefl _), if_pos haL]
      have hoth : ladOth H i = H.b i := by
        unfold ladOth
        rw [if_pos haL]
      by_cases hS : i ∈ S
      · have hr : i ∉ rungs H i S := fun h => by
          have := (hm.mp h).mp hS
          rw [hlab] at this
          exact Bool.false_ne_true this
        rw [if_pos hS, if_neg hr, if_neg (lt_irrefl _), hoth]
      · have hr : i ∈ rungs H i S := hm.mpr ⟨fun h => absurd h hS, fun h => by
          rw [hlab] at h
          exact absurd h Bool.false_ne_true⟩
        rw [if_neg hS, if_pos hr, hback]
    · have hlab : ladLab H i i = true := by
        unfold ladLab
        simp [haL]
      have hback : ladBack H i i = H.b i := by
        unfold ladBack
        rw [if_neg (lt_irrefl _), if_neg haL]
      have hoth : ladOth H i = H.a i := by
        unfold ladOth
        rw [if_neg haL]
      by_cases hS : i ∈ S
      · have hr : i ∈ rungs H i S := hm.mpr (iff_of_true hS hlab)
        rw [if_pos hS, if_pos hr, hback]
      · have hr : i ∉ rungs H i S := fun h => hS ((hm.mp h).mpr hlab)
        rw [if_neg hS, if_neg hr, if_neg (lt_irrefl _), hoth]

/-- A tree gives a descent path. -/
lemma path_of_tree {S : Finset ℕ} (htree : H.IsTree 0 S) :
    IsPath (ladS H L) 0 (L+1) (rungs H L S) := by
  have memV : ∀ y, y ≤ L → y ∈ H.V := fun y hy => by rw [sh.V]; exact mem_range.mpr (by omega)
  refine ⟨rungs_sub sh S, zero_mem_rungs sh S, top_mem_rungs sh S, ?_⟩
  intro j hj hj0
  have hne : ((rungs H L S).filter (· < j)).Nonempty :=
    ⟨0, mem_filter.mpr ⟨zero_mem_rungs sh S, hj0⟩⟩
  have hk := mem_filter.mp (max'_mem _ hne)
  have hmax : ∀ z ∈ rungs H L S, z < j → z ≤ ((rungs H L S).filter (· < j)).max' hne :=
    fun z hz hzj => le_max' _ z (mem_filter.mpr ⟨hz, hzj⟩)
  generalize ((rungs H L S).filter (· < j)).max' hne = k at hk hmax
  refine ⟨k, hk.1, hk.2, ?_, fun z hz hkz => ?_⟩
  · by_contra hc
    push_neg at hc
    have hjL : j ≤ L+1 := (Finset.mem_Icc.mp (rungs_sub sh S hj)).2
    rcases (show j ≤ L ∨ j = L+1 by omega) with hjL | hjL
    · have hb := back_lt sh hj0 hjL
      have hs := ladS_mid sh hj0 hjL
      have hyk : k < ladBack H L j := by omega
      have r := htree (ladBack H L j) (memV _ (by omega))
      apply reach_closed r (fun z => ladBack H L j ≤ z ∧ z ≤ j) _ (by omega)
        ⟨le_rfl, hb.le⟩
      rintro z ⟨hz1, hz2⟩
      rcases eq_or_lt_of_le hz2 with e | e
      · rw [e, step_rungs sh S hj0 hjL, if_pos hj]
        exact ⟨le_rfl, hb.le⟩
      · have hz0 : 0 < z := by omega
        have hzn : z ∉ rungs H L S := fun hz => by have := hmax z hz e; omega
        rw [step_rungs sh S hz0 (by omega), if_neg hzn, if_pos (by omega)]
        omega
    · subst hjL
      have ho := oth_le sh
      by_cases hol : ladOth H L = L
      · rw [ladS_top_loop sh hol] at hc
        have hLn : L ∉ rungs H L S := fun h => by have := hmax L h (by omega); omega
        have r := htree L (memV L le_rfl)
        apply reach_closed r (· = L) _ (by have := sh.pos; omega) rfl
        intro z hz
        rw [hz, step_rungs sh S sh.pos le_rfl, if_neg hLn, if_neg (lt_irrefl _), hol]
      · rw [ladS_top sh hol] at hc
        have hko : k < ladOth H L := by omega
        have r := htree (ladOth H L) (memV _ ho)
        apply reach_closed r (fun z => ladOth H L ≤ z ∧ z ≤ L) _ (by omega) ⟨le_rfl, ho⟩
        rintro z ⟨hz1, hz2⟩
        have hz0 : 0 < z := by omega
        have hzn : z ∉ rungs H L S := fun hz => by have := hmax z hz (by omega); omega
        rw [step_rungs sh S hz0 hz2, if_neg hzn]
        split_ifs with hzL
        · omega
        · exact ⟨le_rfl, ho⟩
  · exact le_of_not_lt (fun hzj => absurd (hmax z hz hzj) (by omega))

/-- A descent path gives a tree. -/
lemma tree_of_path {S : Finset ℕ} (hp : IsPath (ladS H L) 0 (L+1) (rungs H L S)) :
    H.IsTree 0 S := by
  set R := rungs H L S
  have nxt : ∀ y, y ≤ L+1 → ∃ J ∈ R, y ≤ J ∧ ∀ z ∈ R, y ≤ z → J ≤ z := by
    intro y hy
    have hne : (R.filter (y ≤ ·)).Nonempty := ⟨L+1, mem_filter.mpr ⟨top_mem_rungs sh S, hy⟩⟩
    exact ⟨_, (mem_filter.mp (min'_mem _ hne)).1, (mem_filter.mp (min'_mem _ hne)).2,
      fun z hz hyz => min'_le _ z (mem_filter.mpr ⟨hz, hyz⟩)⟩
  -- walking up through unmarked rungs
  have up : ∀ d u j, u + d = j → 1 ≤ u → j ≤ L → (∀ z, u ≤ z → z < j → z ∉ R) →
      Reach (H.step 0 S) 0 j → Reach (H.step 0 S) 0 u := by
    intro d
    induction d with
    | zero => intro u j e _ _ _ h; rw [← e] at h; simpa using h
    | succ d ih =>
      intro u j e h1 hj hgap h
      have hun : u ∉ R := hgap u le_rfl (by omega)
      apply Reach.next
      rw [step_rungs sh S (by omega) (by omega), if_neg hun, if_pos (by omega)]
      exact ih (u+1) j (by omega) (by omega) hj (fun z hz1 hz2 => hgap z (by omega) hz2) h
  have main : ∀ J, ∀ u, u ≤ L → J ∈ R → u ≤ J → (∀ z ∈ R, u ≤ z → J ≤ z) →
      Reach (H.step 0 S) 0 u := by
    intro J
    induction J using Nat.strong_induction_on with
    | _ J ih =>
    intro u huL hJ huJ hmin
    have hgap : ∀ z, u ≤ z → z < J → z ∉ R := fun z h1 h2 hz => by
      have := hmin z hz h1; omega
    by_cases hJ0 : J = 0
    · have : u = 0 := by omega
      rw [this]
      exact Reach.here
    have hu1 : 1 ≤ u := by
      by_contra h
      have : u = 0 := by omega
      exact hgap 0 (by omega) (by omega) (zero_mem_rungs sh S)
    obtain ⟨k, hk, hkJ, hjump, -⟩ := hp.2.2.2 J hJ (by omega)
    have hJL : J ≤ L+1 := (Finset.mem_Icc.mp (rungs_sub sh S hJ)).2
    rcases (show J ≤ L ∨ J = L+1 by omega) with hJL | hJL
    · have hb := back_lt sh (by omega) hJL
      have hs := ladS_mid sh (by omega) hJL
      obtain ⟨J', hJ', hyJ', hmin'⟩ := nxt (ladBack H L J) (by omega)
      have hJ'k : J' ≤ k := hmin' k hk (by omega)
      have ry := ih J' (by omega) _ (by omega) hJ' hyJ' hmin'
      have rJ : Reach (H.step 0 S) 0 J := by
        apply Reach.next
        rw [step_rungs sh S (by omega) hJL, if_pos hJ]
        exact ry
      exact up (J - u) u J (by omega) hu1 hJL hgap rJ
    · subst hJL
      have hku : k < u := by
        by_contra h
        exact hgap k (by omega) hkJ hk
      have ho := oth_le sh
      by_cases hol : ladOth H L = L
      · rw [ladS_top_loop sh hol] at hjump
        omega
      · rw [ladS_top sh hol] at hjump
        obtain ⟨J', hJ', hyJ', hmin'⟩ := nxt (ladOth H L) (by omega)
        have hJ'k : J' ≤ k := hmin' k hk (by omega)
        have ry := ih J' (by omega) _ ho hJ' hyJ' hmin'
        have hLn : L ∉ R := hgap L huL (by omega)
        have rL : Reach (H.step 0 S) 0 L := by
          apply Reach.next
          rw [step_rungs sh S sh.pos le_rfl, if_neg hLn, if_neg (lt_irrefl _)]
          exact ry
        exact up (L - u) u L (by omega) hu1 le_rfl (fun z h1 h2 => hgap z h1 (by omega)) rL
  intro u hu
  rw [sh.V, mem_range] at hu
  obtain ⟨J, hJ, huJ, hmin⟩ := nxt u (by omega)
  exact main J u (by omega) hJ huJ hmin

lemma bset_rungs {S : Finset ℕ} (hS : S ⊆ Icc 1 L) :
    Bset (ladLab H L) (L+1) (rungs H L S) = S := by
  ext i
  unfold Bset
  rw [mem_filter, mem_Ioo]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    have hm := mem_rungs_mid sh (S := S) h0 (show i ≤ L by omega)
    by_cases hr : i ∈ rungs H L S <;> by_cases hs : i ∈ S <;>
      cases hl : ladLab H L i <;> simp_all
  · intro hi
    have := Finset.mem_Icc.mp (hS hi)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hm := mem_rungs_mid sh (S := S) (show 0 < i by omega) (show i ≤ L by omega)
    by_cases hr : i ∈ rungs H L S <;> cases hl : ladLab H L i <;> simp_all

lemma rungs_bset {b : Finset ℕ} (hb : IsPath (ladS H L) 0 (L+1) b) :
    rungs H L (Bset (ladLab H L) (L+1) b) = b := by
  ext i
  by_cases hi : 0 < i ∧ i ≤ L
  · rw [mem_rungs_mid sh hi.1 hi.2]
    unfold Bset
    rw [mem_filter, mem_Ioo]
    cases hl : ladLab H L i <;> by_cases h : i ∈ b <;> simp [h, hi.1, show i < L + 1 by omega]
  · rcases (show i = 0 ∨ i = L+1 ∨ L+1 < i by omega) with e | e | e
    · rw [e]
      exact ⟨fun _ => hb.2.1, fun _ => zero_mem_rungs sh _⟩
    · rw [e]
      exact ⟨fun _ => hb.2.2.1, fun _ => top_mem_rungs sh _⟩
    · constructor
      · intro h
        have := (Finset.mem_Icc.mp (rungs_sub sh _ h)).2
        omega
      · intro h
        have := (hb.mem_Icc h).2
        omega

/-- **Trees rooted at `0` are the descent paths of the ladder**, labels mapped to options. -/
theorem trees_ladder :
    H.trees 0 = (paths (ladS H L) 0 (L+1)).image (Bset (ladLab H L) (L+1)) := by
  ext S
  rw [mem_image]
  constructor
  · intro hS
    obtain ⟨hsub, htree⟩ := mem_trees.mp hS
    have hS' : S ⊆ Icc 1 L := by
      intro i hi
      have h := hsub hi
      have h1 := ne_of_mem_erase h
      have h2 := mem_of_mem_erase h
      rw [sh.V, mem_range] at h2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨rungs H L S, mem_paths.mpr (path_of_tree sh htree), bset_rungs sh hS'⟩
  · rintro ⟨b, hb, rfl⟩
    have hb' := mem_paths.mp hb
    refine mem_trees.mpr ⟨?_, ?_⟩
    · intro i hi
      unfold Bset at hi
      rw [mem_filter, mem_Ioo] at hi
      rw [mem_erase, sh.V, mem_range]
      omega
    · apply tree_of_path sh
      rw [rungs_bset sh hb']
      exact hb'

end ladder

/-- In a path graph with forward arrows, all-forward is a tree rooted at the top. -/
lemma tree_top {H : Graph} {L : ℕ} (hV : H.V = range (L+1))
    (hfwd : ∀ i < L, H.a i = i+1 ∨ H.b i = i+1) : (H.trees L).Nonempty := by
  classical
  refine ⟨(range L).filter (fun i => H.a i ≠ i+1), mem_trees.mpr ⟨?_, ?_⟩⟩
  · intro i hi
    rw [mem_filter, mem_range] at hi
    rw [mem_erase, hV, mem_range]
    omega
  · have key : ∀ d i, i + d = L → Reach (H.step L ((range L).filter (fun i => H.a i ≠ i+1))) L i := by
      intro d
      induction d with
      | zero => intro i e; rw [show i = L by omega]; exact Reach.here
      | succ d ih =>
        intro i e
        apply Reach.next
        have hstep : H.step L ((range L).filter (fun i => H.a i ≠ i+1)) i = i+1 := by
          unfold step
          rw [if_neg (by omega)]
          by_cases h : H.a i = i+1
          · rw [if_neg (by simp [h]), h]
          · rw [if_pos (by simp [h]; omega)]
            rcases hfwd i (by omega) with h' | h'
            · exact absurd h' h
            · exact h'
        rw [hstep]
        exact ih (i+1) (by omega)
    intro u hu
    rw [hV, mem_range] at hu
    exact key (L - u) u (by omega)

end Graph
end SharpT
