import SharpT.Tsharp

/-! The Markov chain tree theorem for two-label chains (paper, Lemma `lem:tree` and
    Section `sec:treegap`, "Trees"), label swapping, and existence of trees.
    Label A (`a`) is taken with probability `α`, label B (`b`) with probability `β`. -/
noncomputable section
namespace SharpT
open Finset Real

/-! ### Facts about `Reach` -/

lemma reach_trans {f : ℕ → ℕ} {x y u : ℕ} (h1 : Reach f y u) (h2 : Reach f x y) :
    Reach f x u := by
  induction h1 with
  | here => exact h2
  | next _ ih => exact Reach.next ih

lemma reach_congr {f g : ℕ → ℕ} {t : ℕ} {V : Finset ℕ} (hV : ∀ z ∈ V, z ≠ t → f z ∈ V)
    (hfg : ∀ z ∈ V, z ≠ t → f z = g z) {u : ℕ} (hu : u ∈ V) (h : Reach f t u) :
    Reach g t u := by
  revert hu
  induction h with
  | here => exact fun _ => Reach.here
  | @next u _ ih =>
    intro hu
    by_cases hut : u = t
    · rw [hut]; exact Reach.here
    · apply Reach.next
      rw [← hfg u hu hut]
      exact ih (hV u hu hut)

lemma reach_iter {f : ℕ → ℕ} {t u : ℕ} : Reach f t u ↔ ∃ k, f^[k] u = t := by
  constructor
  · intro h
    induction h with
    | here => exact ⟨0, rfl⟩
    | next _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k+1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨k, hk⟩
    induction k generalizing u with
    | zero => rw [← hk]; exact Reach.here
    | succ k ih =>
      apply Reach.next
      apply ih
      rw [← Function.iterate_succ_apply]
      exact hk

lemma iter_back {f : ℕ → ℕ} {x y1 y2 k1 k2 : ℕ} (h1 : f^[k1] x = y1) (hf1 : f y1 = x)
    (h2 : f^[k2] x = y2) (hlt : k1 < k2) : f^[k2 - (k1+1)] x = y2 := by
  have e : f^[k1+1] x = x := by rw [Function.iterate_succ_apply', h1, hf1]
  have : f^[(k2 - (k1+1)) + (k1+1)] x = f^[k2 - (k1+1)] x := by
    rw [Function.iterate_add_apply, e]
  rw [show (k2 - (k1+1)) + (k1+1) = k2 by omega, h2] at this
  exact this.symm

/-- On a functional graph, the predecessor of `x` on its cycle is unique. -/
lemma pred_unique {f : ℕ → ℕ} {x y1 y2 : ℕ} (hf1 : f y1 = x) (hf2 : f y2 = x)
    (r1 : Reach f y1 x) (r2 : Reach f y2 x) : y1 = y2 := by
  classical
  have e1 := reach_iter.mp r1
  have e2 := reach_iter.mp r2
  have s1 := Nat.find_spec e1
  have s2 := Nat.find_spec e2
  rcases lt_trichotomy (Nat.find e1) (Nat.find e2) with h | h | h
  · exact absurd (iter_back s1 hf1 s2 h) (Nat.find_min e2 (by omega))
  · rw [h] at s1
    exact s1.symm.trans s2
  · exact absurd (iter_back s2 hf2 s1 h) (Nat.find_min e1 (by omega))

lemma pred_exists {f : ℕ → ℕ} {x : ℕ} {V : Finset ℕ} (hV : ∀ z ∈ V, f z ∈ V) {u : ℕ}
    (h : Reach f x u) (hu : u ∈ V) (hux : u ≠ x) : ∃ y ∈ V, f y = x ∧ Reach f y u := by
  revert hu hux
  induction h with
  | here => intro _ h; exact absurd rfl h
  | @next u _ ih =>
    intro hu _
    by_cases hfu : f u = x
    · exact ⟨u, hu, hfu, Reach.here⟩
    · obtain ⟨y, hy, hfy, ry⟩ := ih (hV u hu) hfu
      exact ⟨y, hy, hfy, Reach.next ry⟩

namespace Graph
variable {G : Graph}

/-! ### Full label choices -/

/-- Every vertex (the root included) follows its chosen label: B on `F`. -/
def full (G : Graph) (F : Finset ℕ) (u : ℕ) : ℕ := if u ∈ F then G.b u else G.a u

lemma full_mem {F : Finset ℕ} {u : ℕ} (hu : u ∈ G.V) : G.full F u ∈ G.V := by
  unfold full
  split_ifs
  · exact G.hb u hu
  · exact G.ha u hu

lemma full_eq_lbl (F : Finset ℕ) (u : ℕ) : G.full F u = G.lbl (decide (u ∈ F)) u := by
  unfold full lbl
  by_cases h : u ∈ F <;> simp [h]

lemma step_full {t : ℕ} {S : Finset ℕ} (c : Bool) {z : ℕ} (hz : z ≠ t) :
    G.step t S z = G.full (lift t c S) z := by
  unfold step full lift
  rw [if_neg hz]
  cases c
  · simp
  · simp [hz]

lemma decide_lift {t : ℕ} {S : Finset ℕ} (c : Bool) (ht : t ∉ S) :
    decide (t ∈ lift t c S) = c := by
  unfold lift
  cases c <;> simp [ht]

lemma erase_lift {t : ℕ} {S : Finset ℕ} (c : Bool) (ht : t ∉ S) : (lift t c S).erase t = S := by
  unfold lift
  cases c
  · simp [erase_eq_of_not_mem ht]
  · simp [erase_insert ht]

lemma lift_erase (t : ℕ) (F : Finset ℕ) : lift t (decide (t ∈ F)) (F.erase t) = F := by
  unfold lift
  by_cases h : t ∈ F
  · simp [h, insert_erase h]
  · simp [h, erase_eq_of_not_mem h]

lemma step_mem_ne {t : ℕ} {S : Finset ℕ} {u : ℕ} (hu : u ∈ G.V) (hut : u ≠ t) :
    G.step t S u ∈ G.V := by
  unfold step
  rw [if_neg hut]
  split_ifs
  · exact G.hb u hu
  · exact G.ha u hu

lemma not_mem_of_tree {t : ℕ} {S : Finset ℕ} (hS : S ∈ G.trees t) : t ∉ S :=
  fun h => (not_mem_erase t G.V) ((mem_trees.mp hS).1 h)

lemma step_mem' {t : ℕ} {S : Finset ℕ} (ht : t ∈ G.V) {u : ℕ} (hu : u ∈ G.V) :
    G.step t S u ∈ G.V := by
  unfold step
  split_ifs
  · exact ht
  · exact G.hb u hu
  · exact G.ha u hu

/-- A tree rooted at `t`, plus any label at `t`, makes every vertex reach `t`. -/
lemma reach_full_of_tree {t : ℕ} {S : Finset ℕ} (ht : t ∈ G.V) (hS : S ∈ G.trees t)
    (c : Bool) {u : ℕ} (hu : u ∈ G.V) : Reach (G.full (lift t c S)) t u :=
  reach_congr (fun z hz _ => step_mem' ht hz) (fun z _ hz => step_full c hz) hu
    ((mem_trees.mp hS).2 u hu)

lemma tree_of_full {t : ℕ} {F : Finset ℕ} (hF : F ⊆ G.V)
    (h : ∀ u ∈ G.V, Reach (G.full F) t u) : F.erase t ∈ G.trees t := by
  rw [mem_trees]
  refine ⟨erase_subset_erase t hF, fun u hu => ?_⟩
  refine reach_congr (fun z hz _ => full_mem hz) (fun z _ hz => ?_) hu (h u hu)
  rw [step_full (decide (t ∈ F)) hz, lift_erase]

open Classical in
/-- Full choices in which every vertex reaches `x` and `x` itself does not loop. -/
def fam (G : Graph) (x : ℕ) : Finset (Finset ℕ) :=
  G.V.powerset.filter (fun F => (∀ u ∈ G.V, Reach (G.full F) x u) ∧ G.full F x ≠ x)

lemma mem_fam {x : ℕ} {F : Finset ℕ} :
    F ∈ G.fam x ↔ F ⊆ G.V ∧ (∀ u ∈ G.V, Reach (G.full F) x u) ∧ G.full F x ≠ x := by
  classical
  unfold fam
  rw [mem_filter, mem_powerset]

/-! ### Weights -/

def pc (α β : ℝ) (c : Bool) : ℝ := if c then β else α

def wt (α β : ℝ) (U S : Finset ℕ) : ℝ := ∏ v ∈ U, if v ∈ S then β else α

/-- Total weight of the trees rooted at `x` (unnormalized stationary mass). -/
def tw (G : Graph) (α β : ℝ) (x : ℕ) : ℝ := ∑ S ∈ G.trees x, wt α β (G.V.erase x) S

lemma wt_lift {α β : ℝ} {x : ℕ} {S : Finset ℕ} (hx : x ∈ G.V) (hS : x ∉ S) (c : Bool) :
    wt α β (G.V.erase x) S * pc α β c = wt α β G.V (lift x c S) := by
  unfold wt
  rw [← mul_prod_erase G.V _ hx, mul_comm]
  congr 1
  · unfold pc lift
    cases c <;> simp [hS]
  · apply prod_congr rfl
    intro v hv
    have hvx : v ≠ x := ne_of_mem_erase hv
    unfold lift
    cases c <;> simp [hvx]

lemma sum_left {α β : ℝ} {x : ℕ} (hx : x ∈ G.V) :
    ∑ c : Bool, (if G.lbl c x ≠ x then G.tw α β x * pc α β c else 0) =
      ∑ F ∈ G.fam x, wt α β G.V F := by
  classical
  have e1 : ∑ c : Bool, (if G.lbl c x ≠ x then G.tw α β x * pc α β c else 0) =
      ∑ p ∈ (univ ×ˢ G.trees x).filter (fun p : Bool × Finset ℕ => G.lbl p.1 x ≠ x),
        wt α β (G.V.erase x) p.2 * pc α β p.1 := by
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro c _
    unfold tw
    split_ifs <;> simp [sum_mul]
  rw [e1]
  apply sum_nbij' (fun p => lift x p.1 p.2) (fun F => (decide (x ∈ F), F.erase x))
  · intro p hp
    obtain ⟨hp1, hl⟩ := mem_filter.mp hp
    have hS := (mem_product.mp hp1).2
    have hxS := not_mem_of_tree hS
    rw [mem_fam]
    refine ⟨?_, fun u hu => reach_full_of_tree hx hS p.1 hu, ?_⟩
    · intro v hv
      unfold lift at hv
      split_ifs at hv
      · rcases mem_insert.mp hv with rfl | hv
        · exact hx
        · exact mem_of_mem_erase ((mem_trees.mp hS).1 hv)
      · exact mem_of_mem_erase ((mem_trees.mp hS).1 hv)
    · rw [full_eq_lbl, decide_lift _ hxS]
      exact hl
  · intro F hF
    rw [mem_fam] at hF
    obtain ⟨hFV, hR, hl⟩ := hF
    rw [mem_filter, mem_product]
    refine ⟨⟨mem_univ _, tree_of_full hFV hR⟩, ?_⟩
    rw [← full_eq_lbl]
    exact hl
  · intro p hp
    have hS := (mem_product.mp (mem_filter.mp hp).1).2
    have hxS := not_mem_of_tree hS
    simp only [decide_lift _ hxS, erase_lift _ hxS]
  · intro F _
    exact lift_erase x F
  · intro p hp
    have hS := (mem_product.mp (mem_filter.mp hp).1).2
    exact wt_lift hx (not_mem_of_tree hS) p.1

lemma sum_right {α β : ℝ} {x : ℕ} (hx : x ∈ G.V) :
    ∑ y ∈ G.V.erase x, ∑ c : Bool, (if G.lbl c y = x then G.tw α β y * pc α β c else 0) =
      ∑ F ∈ G.fam x, wt α β G.V F := by
  classical
  have e1 : ∑ y ∈ G.V.erase x, ∑ c : Bool,
      (if G.lbl c y = x then G.tw α β y * pc α β c else 0) =
      ∑ q ∈ (G.V.erase x).sigma
          (fun y => (univ ×ˢ G.trees y).filter (fun p : Bool × Finset ℕ => G.lbl p.1 y = x)),
        wt α β (G.V.erase q.1) q.2.2 * pc α β q.2.1 := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro y _
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro c _
    unfold tw
    split_ifs <;> simp [sum_mul]
  rw [e1]
  apply sum_bij (fun q _ => lift q.1 q.2.1 q.2.2)
  · rintro ⟨y, c, S⟩ hq
    simp only [mem_sigma, mem_filter, mem_product, mem_univ, true_and] at hq
    obtain ⟨hy, hS, hl⟩ := hq
    have hyS := not_mem_of_tree hS
    have hyV := mem_of_mem_erase hy
    have hyx := ne_of_mem_erase hy
    simp only
    have hfy : G.full (lift y c S) y = x := by rw [full_eq_lbl, decide_lift _ hyS]; exact hl
    rw [mem_fam]
    refine ⟨?_, fun u hu => ?_, ?_⟩
    · intro v hv
      unfold lift at hv
      split_ifs at hv
      · rcases mem_insert.mp hv with rfl | hv
        · exact hyV
        · exact mem_of_mem_erase ((mem_trees.mp hS).1 hv)
      · exact mem_of_mem_erase ((mem_trees.mp hS).1 hv)
    · refine reach_trans (reach_full_of_tree hyV hS c hu) ?_
      apply Reach.next
      rw [hfy]
      exact Reach.here
    · intro hloop
      have r := reach_full_of_tree hyV hS c hx
      exact reach_closed r (· = x) (fun z hz => by rw [hz]; exact hloop) hyx rfl
  · rintro ⟨y1, c1, S1⟩ h1 ⟨y2, c2, S2⟩ h2 heq
    simp only [mem_sigma, mem_filter, mem_product, mem_univ, true_and] at h1 h2 heq
    obtain ⟨hy1, hS1, hl1⟩ := h1
    obtain ⟨hy2, hS2, hl2⟩ := h2
    have n1 := not_mem_of_tree hS1
    have n2 := not_mem_of_tree hS2
    have f1 : G.full (lift y1 c1 S1) y1 = x := by rw [full_eq_lbl, decide_lift _ n1]; exact hl1
    have f2 : G.full (lift y1 c1 S1) y2 = x := by
      rw [heq, full_eq_lbl, decide_lift _ n2]; exact hl2
    have r1 := reach_full_of_tree (mem_of_mem_erase hy1) hS1 c1 hx
    have r2 := reach_full_of_tree (mem_of_mem_erase hy2) hS2 c2 hx
    rw [← heq] at r2
    have e := pred_unique f1 f2 r1 r2
    subst e
    have ec : c1 = c2 := by rw [← decide_lift c1 n1, ← decide_lift c2 n2, heq]
    subst ec
    have eS : S1 = S2 := by rw [← erase_lift c1 n1, ← erase_lift c1 n2, heq]
    subst eS
    rfl
  · intro F hF
    obtain ⟨hFV, hR, hl⟩ := mem_fam.mp hF
    have hxV := full_mem (F := F) hx
    obtain ⟨y, hyV, hfy, ry⟩ := pred_exists (fun z hz => full_mem hz) (hR _ hxV) hxV hl
    have hyx : y ≠ x := by
      intro e
      rw [e] at hfy
      exact hl hfy
    have ryx : Reach (G.full F) y x := Reach.next ry
    have htree : F.erase y ∈ G.trees y :=
      tree_of_full hFV (fun u hu => reach_trans (hR u hu) ryx)
    refine ⟨⟨y, decide (y ∈ F), F.erase y⟩, ?_, ?_⟩
    · rw [mem_sigma]
      refine ⟨mem_erase.mpr ⟨hyx, hyV⟩, mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, htree⟩, ?_⟩⟩
      simp only
      rw [← full_eq_lbl]
      exact hfy
    · exact lift_erase y F
  · rintro ⟨y, c, S⟩ hq
    simp only [mem_sigma, mem_filter, mem_product, mem_univ, true_and] at hq
    obtain ⟨hy, hS, -⟩ := hq
    exact wt_lift (mem_of_mem_erase hy) (not_mem_of_tree hS) c

/-- **Markov chain tree theorem**: tree weights form a stationary measure. -/
theorem mctt {α β : ℝ} (hαβ : α + β = 1) {x : ℕ} (hx : x ∈ G.V) :
    ∑ y ∈ G.V, ∑ c : Bool, (if G.lbl c y = x then G.tw α β y * pc α β c else 0) =
      G.tw α β x := by
  rw [← add_sum_erase _ _ hx, sum_right hx, ← sum_left hx, ← sum_add_distrib]
  have e : ∀ c : Bool, ((if G.lbl c x = x then G.tw α β x * pc α β c else 0) +
      (if G.lbl c x ≠ x then G.tw α β x * pc α β c else 0)) = G.tw α β x * pc α β c := by
    intro c
    by_cases h : G.lbl c x = x <;> simp [h]
  rw [sum_congr rfl (fun c _ => e c), ← mul_sum]
  simp only [Fintype.sum_bool, pc, if_true]
  simp only [Bool.false_eq_true, if_false]
  rw [add_comm β α, hαβ, mul_one]

/-! ### Swapping the labels -/

def swap (G : Graph) : Graph := ⟨G.V, G.b, G.a, G.hb, G.ha⟩

lemma swap_step {t : ℕ} (S : Finset ℕ) {z : ℕ} (hz : z ∈ G.V) :
    G.swap.step t ((G.V.erase t) \ S) z = G.step t S z := by
  unfold step swap
  simp only
  by_cases hzt : z = t
  · simp [hzt]
  · have : z ∈ G.V.erase t := mem_erase.mpr ⟨hzt, hz⟩
    by_cases hzS : z ∈ S <;> simp [hzt, hzS, this]

lemma swap_trees (t : ℕ) :
    G.swap.trees t = (G.trees t).image (fun S => (G.V.erase t) \ S) := by
  ext S'
  rw [mem_image]
  constructor
  · intro h
    obtain ⟨hsub, htree⟩ := mem_trees.mp h
    have hsub : S' ⊆ G.V.erase t := hsub
    refine ⟨(G.V.erase t) \ S', ?_, Finset.sdiff_sdiff_eq_self hsub⟩
    rw [mem_trees]
    refine ⟨sdiff_subset, fun u hu => ?_⟩
    refine reach_congr (V := G.V) (fun z hz hzt => step_mem_ne (G := G.swap) hz hzt)
      (fun z hz _ => ?_) hu (htree u hu)
    have := swap_step (G := G) (t := t) ((G.V.erase t) \ S') hz
    rw [Finset.sdiff_sdiff_eq_self hsub] at this
    exact this
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨hsub, htree⟩ := mem_trees.mp hS
    rw [mem_trees]
    refine ⟨sdiff_subset, fun u hu => ?_⟩
    have hV : ∀ z ∈ G.V, z ≠ t → G.step t S z ∈ G.V := fun z hz hzt => step_mem_ne hz hzt
    exact reach_congr hV (fun z hz _ => (swap_step S hz).symm) hu (htree u hu)

lemma sdiff_injOn (t : ℕ) :
    Set.InjOn (fun S => (G.V.erase t) \ S) ↑(G.trees t) := by
  intro S1 h1 S2 h2 e
  have s1 := (mem_trees.mp (mem_coe.mp h1)).1
  have s2 := (mem_trees.mp (mem_coe.mp h2)).1
  simp only at e
  rw [← Finset.sdiff_sdiff_eq_self s1, ← Finset.sdiff_sdiff_eq_self s2, e]

lemma sum_swap (t : ℕ) (f : ℕ → ℝ) :
    ∑ S ∈ G.swap.trees t, f S.card = ∑ S ∈ G.trees t, f ((G.V.erase t).card - S.card) := by
  rw [swap_trees, sum_image (sdiff_injOn t)]
  apply sum_congr rfl
  intro S hS
  rw [card_sdiff (mem_trees.mp hS).1]

lemma card_swap (t : ℕ) : (G.swap.trees t).card = (G.trees t).card := by
  rw [swap_trees, card_image_of_injOn (sdiff_injOn t)]

lemma conn_swap {u v : ℕ} : G.swap.Conn u v ↔ G.Conn u v := by
  unfold Conn IsWalk swap
  simp only
  constructor <;> rintro ⟨n, x, h0, hn, hw⟩ <;>
    exact ⟨n, x, h0, hn, fun i hi => (hw i hi).symm⟩

lemma wt_swap {α β : ℝ} {U S : Finset ℕ} (hS : S ⊆ U) : wt β α U S = wt α β U (U \ S) := by
  unfold wt
  apply prod_congr rfl
  intro v hv
  by_cases h : v ∈ S <;> simp [h, hv]

lemma tw_swap {α β : ℝ} (x : ℕ) : G.tw β α x = G.swap.tw α β x := by
  unfold tw
  rw [swap_trees, sum_image (sdiff_injOn x)]
  apply sum_congr rfl
  intro S hS
  exact wt_swap (mem_trees.mp hS).1

/-! ### Existence of trees -/

/-- If every vertex can reach `t`, a tree rooted at `t` exists. -/
lemma tree_exists {t : ℕ} (ht : t ∈ G.V) (h : ∀ u ∈ G.V, G.Conn u t) :
    (G.trees t).Nonempty := by
  classical
  let P : ℕ → ℕ → Prop := fun u k => ∃ x : ℕ → ℕ, x 0 = u ∧ x k = t ∧ G.IsWalk x k
  have hP : ∀ u ∈ G.V, ∃ k, P u k := fun u hu => by
    obtain ⟨k, x, h0, hk, hw⟩ := h u hu
    exact ⟨k, x, h0, hk, hw⟩
  let d : ℕ → ℕ := fun u => if hu : ∃ k, P u k then Nat.find hu else 0
  have key : ∀ u ∈ G.V, u ≠ t → d (G.a u) < d u ∨ d (G.b u) < d u := by
    intro u hu hut
    have ex := hP u hu
    have hdu : d u = Nat.find ex := dif_pos ex
    obtain ⟨x, h0, hk, hw⟩ := Nat.find_spec ex
    have hk0 : Nat.find ex ≠ 0 := by
      intro e
      rw [e, h0] at hk
      exact hut hk
    have hsh : ∀ v, x 1 = v → v ∈ G.V → d v < d u := by
      intro v hv hvV
      have ex' := hP v hvV
      have hdv : d v = Nat.find ex' := dif_pos ex'
      rw [hdv, hdu]
      have : P v (Nat.find ex - 1) := ⟨fun i => x (i+1), hv, by
        show x (Nat.find ex - 1 + 1) = t
        rw [show Nat.find ex - 1 + 1 = Nat.find ex by omega]; exact hk,
        fun i hi => hw (i+1) (by omega)⟩
      have := Nat.find_min' ex' this
      omega
    rcases hw 0 (by omega) with e | e
    · rw [h0] at e
      exact Or.inl (hsh _ e (G.ha u hu))
    · rw [h0] at e
      exact Or.inr (hsh _ e (G.hb u hu))
  let S := (G.V.erase t).filter (fun u => ¬ d (G.a u) < d u)
  refine ⟨S, mem_trees.mpr ⟨filter_subset _ _, ?_⟩⟩
  have main : ∀ k, ∀ u ∈ G.V, d u = k → Reach (G.step t S) t u := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro u hu hdk
    by_cases hut : u = t
    · rw [hut]; exact Reach.here
    apply Reach.next
    have hstep : G.step t S u = if u ∈ S then G.b u else G.a u := by
      unfold step; rw [if_neg hut]
    by_cases huS : u ∈ S
    · have hna : ¬ d (G.a u) < d u := (mem_filter.mp huS).2
      have hb : d (G.b u) < d u := (key u hu hut).resolve_left hna
      rw [hstep, if_pos huS]
      exact ih _ (by omega) _ (G.hb u hu) rfl
    · have ha : d (G.a u) < d u := by
        refine Classical.byContradiction fun hc => ?_
        exact huS (mem_filter.mpr ⟨mem_erase.mpr ⟨hut, hu⟩, hc⟩)
      rw [hstep, if_neg huS]
      exact ih _ (by omega) _ (G.ha u hu) rfl
  exact fun u hu => main _ u hu rfl

end Graph
end SharpT
