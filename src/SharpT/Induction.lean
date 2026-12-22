import SharpT.Selection

/-! The induction behind the minority-count lemma, for any class of finite families
    that is closed under fixing one coordinate and always offers a good split.
    Unnormalized form: `N log N ≤ C Σ_x min(c_x, N - c_x)`. -/
noncomputable section
namespace SharpT
open Finset Real

abbrev Fam := Finset (Finset ℕ)

/-- Members with coordinate `x` present (`true`) or absent (`false`). -/
def ev (F : Fam) (x : ℕ) : Bool → Fam
  | true => F.filter (x ∈ ·)
  | false => F.filter (x ∉ ·)

def cnt (F : Fam) (x : ℕ) : ℕ := (ev F x true).card

/-- Minority count at `x`. -/
def mc (F : Fam) (x : ℕ) : ℝ := min (cnt F x : ℝ) ((F.card : ℝ) - cnt F x)

def Bound (U : Finset ℕ) (F : Fam) : Prop :=
  (F.card : ℝ) * log F.card ≤ C * ∑ x ∈ U, mc F x

lemma mem_ev {F : Fam} {x : ℕ} {e : Bool} {b : Finset ℕ} :
    b ∈ ev F x e ↔ b ∈ F ∧ (x ∈ b ↔ e = true) := by
  cases e <;> simp [ev]

lemma ev_subset (F : Fam) (x : ℕ) (e : Bool) : ev F x e ⊆ F := by
  intro b hb
  exact (mem_ev.mp hb).1

lemma card_ev_add (F : Fam) (x : ℕ) (e : Bool) :
    (ev F x e).card + (ev F x (!e)).card = F.card := by
  cases e
  · rw [add_comm]
    exact filter_card_add_filter_neg_card_eq_card _
  · exact filter_card_add_filter_neg_card_eq_card _

lemma ev_comm (F : Fam) (x y : ℕ) (e f : Bool) :
    ev (ev F x e) y f = ev (ev F y f) x e := by
  ext b
  simp only [mem_ev]
  tauto

lemma cnt_ev_add (F : Fam) (x k : ℕ) (e : Bool) :
    cnt (ev F x e) k + cnt (ev F x (!e)) k = cnt F k := by
  unfold cnt
  rw [ev_comm _ x k e true, ev_comm _ x k (!e) true]
  exact card_ev_add _ _ _

lemma cnt_le (F : Fam) (x : ℕ) : cnt F x ≤ F.card := card_le_card (ev_subset _ _ _)

lemma mc_nonneg (F : Fam) (x : ℕ) : 0 ≤ mc F x := by
  have h : (cnt F x : ℝ) ≤ F.card := by exact_mod_cast cnt_le F x
  exact le_min (Nat.cast_nonneg _) (by linarith)

lemma mc_const {G : Fam} {x : ℕ} (h : (∀ b ∈ G, x ∈ b) ∨ (∀ b ∈ G, x ∉ b)) :
    mc G x = 0 := by
  unfold mc cnt
  rcases h with h | h
  · have e : ev G x true = G := filter_true_of_mem h
    rw [e, sub_self, min_eq_right (Nat.cast_nonneg _)]
  · have e : ev G x true = ∅ := filter_false_of_mem h
    rw [e, card_empty, Nat.cast_zero, min_eq_left (by simp)]

lemma bound_small (U : Finset ℕ) {F : Fam} (h : F.card ≤ 1) : Bound U F := by
  unfold Bound
  have r : (F.card : ℝ) * log F.card = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e <;> simp [e]
  rw [r]
  exact mul_nonneg Cpos.le (sum_nonneg fun x _ => mc_nonneg F x)

lemma ent_scale {n N : ℝ} (hn : 0 ≤ n) (hN : 0 < N) :
    N * ent (n/N) = n * log N - n * log n := by
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    simp [ent]
  · have e : N * (n/N) = n := by field_simp
    calc N * ent (n/N) = -(N * (n/N)) * (log n - log N) := by
          unfold ent
          rw [log_div h.ne' hN.ne']
          ring
      _ = _ := by rw [e]; ring

/-- One step of the induction: a three-way split whose entropy is paid by the
    coordinates in `X`, which the split makes deterministic. -/
lemma split {U : Finset ℕ} {F A B R : Fam} (X : Finset ℕ)
    (hcard : A.card + B.card + R.card = F.card)
    (hcnt : ∀ k, cnt A k + cnt B k + cnt R k = cnt F k)
    (hX : ∀ x ∈ X, mc A x = 0 ∧ mc B x = 0 ∧ mc R x = 0)
    (hcov : ∀ k ∉ U, cnt F k = 0) (hpos : 0 < F.card)
    (hent : (F.card : ℝ) * (ent (A.card / F.card) + ent (B.card / F.card) +
      ent (R.card / F.card)) ≤ C * ∑ x ∈ X, mc F x)
    (bA : Bound U A) (bB : Bound U B) (bR : Bound U R) : Bound U F := by
  unfold Bound at *
  have hN : (0:ℝ) < F.card := by exact_mod_cast hpos
  have ec : (F.card : ℝ) = A.card + B.card + R.card := by exact_mod_cast hcard.symm
  have chain : (F.card : ℝ) * log F.card =
      (A.card : ℝ) * log A.card + (B.card : ℝ) * log B.card + (R.card : ℝ) * log R.card +
      (F.card : ℝ) * (ent (A.card / F.card) + ent (B.card / F.card) +
        ent (R.card / F.card)) := by
    rw [mul_add, mul_add, ent_scale (Nat.cast_nonneg _) hN, ent_scale (Nat.cast_nonneg _) hN,
      ent_scale (Nat.cast_nonneg _) hN]
    have : (F.card : ℝ) * log F.card =
        (A.card + B.card + R.card : ℝ) * log F.card := by rw [← ec]
    linarith
  -- superadditivity of the minority count
  have sup : ∀ k, mc A k + mc B k + mc R k ≤ mc F k := by
    intro k
    unfold mc
    have e1 : (cnt F k : ℝ) = cnt A k + cnt B k + cnt R k := by exact_mod_cast (hcnt k).symm
    rw [e1, ec]
    apply le_min
    · linarith [min_le_left (cnt A k : ℝ) (A.card - cnt A k),
        min_le_left (cnt B k : ℝ) (B.card - cnt B k),
        min_le_left (cnt R k : ℝ) (R.card - cnt R k)]
    · linarith [min_le_right (cnt A k : ℝ) (A.card - cnt A k),
        min_le_right (cnt B k : ℝ) (B.card - cnt B k),
        min_le_right (cnt R k : ℝ) (R.card - cnt R k)]
  have off : ∀ k ∉ U, mc F k = 0 := by
    intro k hk
    unfold mc
    rw [hcov k hk, Nat.cast_zero, sub_zero, min_eq_left (Nat.cast_nonneg _)]
  have hXU : ∑ x ∈ X, mc F x = ∑ k ∈ U, if k ∈ X then mc F k else 0 := by
    rw [sum_ite_mem, inter_comm]
    symm
    apply sum_subset inter_subset_left
    intro k hk hk'
    apply off
    intro hu
    exact hk' (mem_inter.mpr ⟨hk, hu⟩)
  have key : ∑ k ∈ U, mc A k + ∑ k ∈ U, mc B k + ∑ k ∈ U, mc R k + ∑ x ∈ X, mc F x ≤
      ∑ k ∈ U, mc F k := by
    rw [hXU, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    split_ifs with hk
    · obtain ⟨a, b, c⟩ := hX k hk
      rw [a, b, c]
      linarith
    · linarith [sup k]
  have m := mul_le_mul_of_nonneg_left key Cpos.le
  rw [mul_add, mul_add, mul_add] at m
  linarith

/-- A good split: one balanced coordinate, or two disjoint minority events. -/
def Good (F : Fam) : Prop :=
  (∃ x, u ≤ (cnt F x : ℝ) / F.card ∧ (cnt F x : ℝ) / F.card ≤ r) ∨
  (∃ x y : ℕ, ∃ ex ey : Bool, x ≠ y ∧ Disjoint (ev F x ex) (ev F y ey) ∧
    Counts.Paid ((ev F x ex).card / F.card) ((ev F y ey).card / F.card) ∧
    0 < (ev F x ex).card + (ev F y ey).card)

lemma u_lt_half : u < 1/2 := by unfold u; linarith [r_bounds.1]

lemma card_ev_le_mc {F : Fam} {x : ℕ} {e : Bool}
    (h : ((ev F x e).card : ℝ) ≤ F.card / 2) : ((ev F x e).card : ℝ) ≤ mc F x := by
  have s := card_ev_add F x e
  have s' : ((ev F x e).card : ℝ) + (ev F x (!e)).card = F.card := by exact_mod_cast s
  unfold mc cnt
  cases e
  · have s2 := card_ev_add F x true
    have s2' : ((ev F x true).card : ℝ) + (ev F x false).card = F.card := by exact_mod_cast s2
    apply le_min <;> simp only [Bool.not_false] at s' <;> linarith
  · apply le_min <;> simp only [Bool.not_true] at s' <;> linarith

lemma scale2 {N a b K : ℝ} (h : N ≠ 0) : N * (K * (a/N + b/N)) = K * (a+b) := by
  field_simp

/-- The induction. -/
theorem induct (P : Fam → Prop) (U : Finset ℕ)
    (hP : ∀ F x e, P F → P (ev F x e))
    (hgood : ∀ F, P F → 2 ≤ F.card → Good F) :
    ∀ F, P F → (∀ b ∈ F, b ⊆ U) → Bound U F := by
  suffices h : ∀ N, ∀ F : Fam, F.card = N → P F → (∀ b ∈ F, b ⊆ U) → Bound U F from
    fun F => h _ F rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F hN hF hU
  by_cases small : F.card ≤ 1
  · exact bound_small U small
  have hpos : 0 < F.card := by omega
  have hNr : (0:ℝ) < F.card := by exact_mod_cast hpos
  have sub : ∀ G ⊆ F, ∀ b ∈ G, b ⊆ U := fun G hG b hb => hU b (hG hb)
  have rec : ∀ G, G ⊆ F → P G → G.card < F.card → Bound U G :=
    fun G hG hPG hlt => ih G.card (hN ▸ hlt) G rfl hPG (sub G hG)
  have hcov : ∀ k ∉ U, cnt F k = 0 := by
    intro k hk
    unfold cnt
    rw [card_eq_zero]
    apply filter_false_of_mem
    intro b hb hkb
    exact hk (hU b hb hkb)
  rcases hgood F hF (by omega) with ⟨x, lo, hi⟩ | ⟨x, y, ex, ey, hxy, hdis, paid, hpos2⟩
  · -- a balanced coordinate
    have q1 : ((cnt F x : ℝ)) / F.card < 1 := lt_of_le_of_lt hi (by linarith [r_bounds.2])
    have q0 : 0 < ((cnt F x : ℝ)) / F.card := lt_of_lt_of_le upos lo
    have c1 : cnt F x < F.card := by
      have : (cnt F x : ℝ) < F.card := by rwa [div_lt_one hNr] at q1
      exact_mod_cast this
    have c0 : 0 < cnt F x := by
      have : (0:ℝ) < cnt F x := by
        rcases (div_pos_iff.mp q0) with h | h
        · exact h.1
        · linarith [h.2]
      exact_mod_cast this
    have s := card_ev_add F x true
    simp only [Bool.not_true] at s
    apply split {x} (A := ev F x true) (B := ∅) (R := ev F x false)
    · simpa using s
    · intro k
      have := cnt_ev_add F x k true
      simp only [Bool.not_true] at this
      simp [cnt, ev] at this ⊢
      omega
    · intro z hz
      rw [mem_singleton] at hz
      subst hz
      refine ⟨mc_const (Or.inl fun b hb => ?_), mc_const (Or.inl fun b hb => ?_),
        mc_const (Or.inr fun b hb => ?_)⟩
      · exact (mem_ev.mp hb).2.mpr rfl
      · simp at hb
      · intro h
        exact absurd ((mem_ev.mp hb).2.mp h) (by simp)
    · exact hcov
    · exact hpos
    · rw [sum_singleton]
      have eR : ((ev F x false).card : ℝ) / F.card = 1 - (cnt F x : ℝ) / F.card := by
        have : ((ev F x false).card : ℝ) = F.card - cnt F x := by
          unfold cnt
          have : ((ev F x true).card : ℝ) + (ev F x false).card = F.card := by
            exact_mod_cast s
          linarith
        rw [this]
        field_simp
      have b := binary_min lo hi
      rw [eR, card_empty, Nat.cast_zero, zero_div]
      have e0 : ent 0 = 0 := by simp [ent]
      rw [e0, add_zero]
      unfold cnt at b ⊢
      unfold mc cnt
      have m := mul_le_mul_of_nonneg_left b hNr.le
      have e1 : (F.card : ℝ) * (((ev F x true).card : ℝ) / F.card) = (ev F x true).card := by
        field_simp
      have e2 : (F.card : ℝ) * (1 - ((ev F x true).card : ℝ) / F.card) =
          F.card - (ev F x true).card := by
        field_simp
      have e3 : (F.card : ℝ) * (C * min (((ev F x true).card : ℝ) / F.card)
          (1 - ((ev F x true).card : ℝ) / F.card)) =
          C * min ((ev F x true).card : ℝ) (F.card - (ev F x true).card) := by
        rw [mul_left_comm, mul_min_of_nonneg _ _ hNr.le, e1, e2]
      linarith
    · exact rec _ (ev_subset _ _ _) (hP F x true hF) (by unfold cnt at c1; exact c1)
    · exact bound_small U (by simp)
    · apply rec _ (ev_subset _ _ _) (hP F x false hF)
      have := s
      unfold cnt at c0
      omega
  · -- two disjoint minority events
    obtain ⟨a0, au, b0, bu, ab1, hent⟩ := paid
    have s1 := card_ev_add F x ex
    have s2 := card_ev_add (ev F x (!ex)) y ey
    have t1 := fun k => cnt_ev_add F x k ex
    have t2 := fun k => cnt_ev_add (ev F x (!ex)) y k ey
    set A := ev F x ex with hAdef
    set B := ev F y ey with hBdef
    set R := ev (ev F x (!ex)) y (!ey) with hRdef
    have hBsub : ev (ev F x (!ex)) y ey = B := by
      ext b
      simp only [B, mem_ev]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        have nA : b ∉ A := fun hA => disjoint_left.mp hdis hA (mem_ev.mpr ⟨h1, h3⟩)
        simp only [A, mem_ev, not_and] at nA
        have := nA h1
        cases ex <;> simp_all
    rw [hBsub] at s2
    have hcard : A.card + B.card + R.card = F.card := by omega
    have Au : ((A.card : ℝ)) ≤ u * F.card := by
      have := (div_le_iff₀ hNr).mp au
      linarith
    have Bu : ((B.card : ℝ)) ≤ u * F.card := by
      have := (div_le_iff₀ hNr).mp bu
      linarith
    have uh := u_lt_half
    have uN : u * F.card < F.card := mul_lt_of_lt_one_left hNr (by linarith)
    have uH : u * F.card ≤ F.card / 2 := by linarith [mul_le_mul_of_nonneg_right uh.le hNr.le]
    have hA1 : A.card < F.card := by
      have : (A.card : ℝ) < F.card := by linarith
      exact_mod_cast this
    have hB1 : B.card < F.card := by
      have : (B.card : ℝ) < F.card := by linarith
      exact_mod_cast this
    have hR1 : R.card < F.card := by omega
    have constR : ∀ b ∈ R, (x ∈ b ↔ (!ex) = true) ∧ (y ∈ b ↔ (!ey) = true) := by
      intro b hb
      have h := mem_ev.mp hb
      exact ⟨(mem_ev.mp h.1).2, h.2⟩
    have toConst : ∀ (G : Fam) (z : ℕ) (e : Bool), (∀ b ∈ G, (z ∈ b ↔ e = true)) →
        mc G z = 0 := by
      intro G z e h
      cases e
      · exact mc_const (Or.inr fun b hb hz => by simpa using (h b hb).mp hz)
      · exact mc_const (Or.inl fun b hb => (h b hb).mpr rfl)
    have yA : ∀ b ∈ A, (y ∈ b ↔ (!ey) = true) := by
      intro b hb
      have h1 := (mem_ev.mp hb).1
      have nB : b ∉ B := fun hB => disjoint_left.mp hdis hb hB
      simp only [B, mem_ev, not_and] at nB
      have := nB h1
      cases ey <;> simp_all
    have xB : ∀ b ∈ B, (x ∈ b ↔ (!ex) = true) := by
      intro b hb
      have h1 := (mem_ev.mp hb).1
      have nA : b ∉ A := fun hA => disjoint_left.mp hdis hA hb
      simp only [A, mem_ev, not_and] at nA
      have := nA h1
      cases ex <;> simp_all
    apply split {x, y} (A := A) (B := B) (R := R) hcard
    · intro k
      have u1 := t1 k
      have u2 := t2 k
      rw [hBsub] at u2
      omega
    · intro z hz
      rcases mem_insert.mp hz with h | h
      · subst h
        exact ⟨toConst A z ex fun b hb => (mem_ev.mp hb).2, toConst B z _ xB,
          toConst R z _ fun b hb => (constR b hb).1⟩
      · rw [mem_singleton] at h
        subst h
        exact ⟨toConst A z _ yA, toConst B z ey fun b hb => (mem_ev.mp hb).2,
          toConst R z _ fun b hb => (constR b hb).2⟩
    · exact hcov
    · exact hpos
    · rw [sum_pair hxy]
      have eR : ((R.card : ℝ)) / F.card =
          1 - (A.card : ℝ) / F.card - (B.card : ℝ) / F.card := by
        have : (R.card : ℝ) = F.card - A.card - B.card := by
          have : ((A.card + B.card + R.card : ℕ) : ℝ) = F.card := by exact_mod_cast hcard
          push_cast at this
          linarith
        rw [this]
        field_simp
      rw [eR]
      have mx : (A.card : ℝ) ≤ mc F x := card_ev_le_mc (by linarith)
      have my : (B.card : ℝ) ≤ mc F y := card_ev_le_mc (by linarith)
      have m := mul_le_mul_of_nonneg_left hent hNr.le
      have e1 : (F.card : ℝ) * (C * ((A.card : ℝ) / F.card + (B.card : ℝ) / F.card)) =
          C * (A.card + B.card) := scale2 hNr.ne'
      rw [e1] at m
      have := mul_le_mul_of_nonneg_left (add_le_add mx my) Cpos.le
      linarith
    · exact rec A (ev_subset _ _ _) (hP F x ex hF) hA1
    · exact rec B (ev_subset _ _ _) (hP F y ey hF) hB1
    · exact rec R ((ev_subset _ _ _).trans (ev_subset _ _ _))
        (hP _ y _ (hP F x _ hF)) hR1

/-! ### Transport along an injective relabelling -/

lemma ev_image {G : Fam} {φ : Finset ℕ → Finset ℕ} {ψ : ℕ → ℕ}
    (hc : ∀ b ∈ G, ∀ x, ψ x ∈ φ b ↔ x ∈ b) (x : ℕ) (e : Bool) :
    ev (G.image φ) (ψ x) e = (ev G x e).image φ := by
  ext b'
  simp only [mem_ev, mem_image]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, h⟩
    exact ⟨b, ⟨hb, (hc b hb x).symm.trans h⟩, rfl⟩
  · rintro ⟨b, ⟨hb, h⟩, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, (hc b hb x).trans h⟩

lemma good_image {G : Fam} {φ : Finset ℕ → Finset ℕ} {ψ : ℕ → ℕ}
    (hφ : Set.InjOn φ G) (hψ : Function.Injective ψ)
    (hc : ∀ b ∈ G, ∀ x, ψ x ∈ φ b ↔ x ∈ b) (h : Good G) : Good (G.image φ) := by
  have cardE : ∀ x e, (ev (G.image φ) (ψ x) e).card = (ev G x e).card := by
    intro x e
    rw [ev_image hc]
    exact card_image_of_injOn (hφ.mono (ev_subset _ _ _))
  have cardG : (G.image φ).card = G.card := card_image_of_injOn hφ
  rcases h with ⟨x, lo, hi⟩ | ⟨x, y, ex, ey, hxy, hdis, paid, hpos⟩
  · left
    refine ⟨ψ x, ?_, ?_⟩ <;> unfold cnt <;> rw [cardE, cardG] <;> assumption
  · right
    refine ⟨ψ x, ψ y, ex, ey, hψ.ne hxy, ?_, ?_, ?_⟩
    · rw [ev_image hc, ev_image hc, disjoint_left]
      intro b' h1 h2
      obtain ⟨b, hb, rfl⟩ := mem_image.mp h1
      obtain ⟨c, hc', he⟩ := mem_image.mp h2
      have := hφ (ev_subset _ _ _ hc') (ev_subset _ _ _ hb) he
      rw [this] at hc'
      exact disjoint_left.mp hdis hb hc'
    · rw [cardE, cardE, cardG]
      exact paid
    · rw [cardE, cardE]
      exact hpos

end SharpT
