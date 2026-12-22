import SharpT.Compare
import SharpT.Tsharp

/-! Carry every supporting line through vertex elimination. Adding branches now
    requires only addition of linear inequalities, even for empty branches. -/
noncomputable section
namespace SharpT.Graph
open Finset Real Reciprocal
def Dual (G : Graph) (t m : ℕ) : Prop :=
  ∀ w : ℝ, 0 < w → w < 1 → ∀ y r : ℝ, 0 < y → 0 < r → y^(alpha w) = r*y →
    alpha w*r*G.Pw t w ≤ G.Pw t w⁻¹ + (alpha w-1)*r*y*(G.trees m).card

namespace DualProof
def Claim (n : ℕ) : Prop :=
  ∀ G : Graph, G.V.card = n → ∀ t m, t ∈ G.V → m ∈ G.V → (G.trees t).Nonempty →
    G.Conn t m → (G.trees m).Nonempty ∧ G.Dual t m


lemma same_root (G : Graph) (t : ℕ) : G.Dual t t := by
  intro w hw hw1 y r hy hr e
  have ha := (reference hw hw1).az
  have u := line ha (show (0:ℝ) ≤ 1 by norm_num) hy e
  rw [Real.one_rpow] at u
  unfold Pw
  have b : ∀ S : Finset ℕ, alpha w*r*w^S.card ≤ w⁻¹^S.card + (alpha w-1)*r*y := by
    intro S
    have x := mul_le_mul_of_nonneg_left (pow_le_one₀ hw.le hw1.le (n := S.card))
      (mul_nonneg (zero_le_one.trans ha) hr.le)
    linarith only [x,u,one_le_pow₀ ((one_le_inv₀ hw).mpr hw1.le) (n := S.card)]
  rw [mul_sum]
  have a := sum_le_sum (s := G.trees t) (fun S _ => b S)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm ((G.trees t).card : ℝ)] at a
  exact a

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


lemma branch_bound (c : Bool) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {y r : ℝ} (hy : 0 < y) (hr : 0 < r) (e : y^(alpha w) = r*y) :
    alpha w*r*(∑ S ∈ G.br t v c, w ^ S.card) ≤
      (∑ S ∈ G.br t v c, w⁻¹ ^ S.card) + (alpha w-1)*r*y*(G.br m v c).card := by
  have ha := (reference hw0 hw1).az
  have a0 : 0 ≤ alpha w := zero_le_one.trans ha
  have a1 : 0 ≤ alpha w-1 := sub_nonneg.mpr ha
  by_cases hl : G.lbl c v = v
  · rw [br_loop hv hvt hl,br_loop hv hvm hl]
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

    have bound := bd w hw0 hw1 y r hy hr e
    have ep (u : ℝ) : ∑ S ∈ G.br t v c, u ^ S.card = (if c then u else 1) * G'.Pw t u := by
      rw [br_elim hv hvt h1 hl, sum_image (lift_injOn c hvG)]
      unfold Pw
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [card_lift c (notin t S hS)]
      cases c <;> simp [pow_succ,mul_comm]
    have eM : (G.br m v c).card = (G'.trees m).card := by
      rw [br_elim hv hvm h1 hl, card_image_of_injOn (lift_injOn c hvG)]
    rw [ep,ep,eM]
    have lo : (if c then w else 1) ≤ 1 := by split <;> linarith
    have hi : 1 ≤ (if c then w⁻¹ else 1) := by split; exact (one_le_inv₀ hw0).mpr hw1.le; exact le_rfl
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (G'.Pw_nonneg t hw0.le) lo) (mul_nonneg a0 hr.le))
      (bound.trans (add_le_add_right
        (le_mul_of_one_le_left (G'.Pw_nonneg t (inv_pos.mpr hw0).le) hi) _))
  · have he : G.br t v c = ∅ := by
      rw [br_elim hv hvt h1 hl, not_nonempty_iff_eq_empty.mp hT', image_empty]
    rw [he]
    rw [sum_empty,sum_empty,mul_zero,zero_add]
    positivity

/-- Eliminating `v` reduces the theorem to two smaller graphs. -/
theorem elim_case (hT : (G.trees t).Nonempty) : (G.trees m).Nonempty ∧ G.Dual t m := by
  constructor
  · obtain ⟨S, hS⟩ := hT
    have hne : (G.br t v (decide (v ∈ S))).Nonempty := ⟨S, mem_filter.mpr ⟨hS, rfl⟩⟩
    obtain ⟨S2, hS2⟩ := branch_nonempty ih hn ht hm hv hvt hvm hconn _ hne
    exact ⟨S2, (mem_filter.mp hS2).1⟩

  · intro w hw0 hw1 y r hy hr e
    have b1 := branch_bound ih hn ht hm hv hvt hvm hconn true hw0 hw1 hy hr e
    have b0 := branch_bound ih hn ht hm hv hvt hvm hconn false hw0 hw1 hy hr e
    unfold Pw
    rw [trees_split (G := G) t v (fun S => w ^ S.card),
      trees_split (G := G) t v (fun S => w⁻¹ ^ S.card), card_trees_split (G := G) m v]
    push_cast
    linarith only [b1,b0]

end step

/-! ### All vertices on a shortest walk: the ladder -/

lemma ladder_case {G : Graph} {t m L : ℕ} {x : ℕ → ℕ} (mw : G.MinWalk t m L x)
    (ht : t ∈ G.V) (hL : 0 < L) (hT : (G.trees t).Nonempty)
    (hall : ∀ v ∈ G.V, ∃ i ≤ L, x i = v)
    (hnd : ¬ ∃ i, 0 < i ∧ i < L ∧ (G.a (x i) = x i ∨ G.a (x i) = x (i+1)) ∧
      (G.b (x i) = x i ∨ G.b (x i) = x (i+1))) :
    (G.trees m).Nonempty ∧ G.Dual t m := by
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

  intro w hw0 hw1 y r hy hr e
  have hT1 : (1:ℝ) ≤ (G.trees m).card := by exact_mod_cast card_pos.mpr hTm
  have ep (u : ℝ) : G.Pw t u = ∑ S ∈ H.trees 0, u ^ S.card := by
    unfold Pw
    rw [← mw.start]
    exact sum_relabel hV hx (show 0 < L+1 by omega) (fun k => u ^ k)
  have wl : (G.Pw t w)^(alpha w) ≤ G.Pw t w⁻¹ := by
    rw [ep,ep,trees_ladder sh,sum_image (bset_inj _),sum_image (bset_inj _)]
    exact ladder (lad_ladS sh) (ladLab H L) hw0 hw1
  have ha := (reference hw0 hw1).az
  have u := (line ha (G.Pw_nonneg t hw0.le) hy e).trans wl
  linarith only [u,le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) hr.le) hy.le) hT1]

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


end DualProof

theorem dual_log {G : Graph} {t m : ℕ} (ht : t ∈ G.V) (hm : m ∈ G.V)
    (hT : (G.trees t).Nonempty) (con : G.Conn t m) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    alpha w * (log (G.Pw t w) - log (G.trees m).card) ≤
      log (G.Pw t w⁻¹) - log (G.trees m).card := by
  obtain ⟨ne,bd⟩ := DualProof.claim _ G rfl t m ht hm hT con
  let M := ((G.trees m).card : ℝ)
  have pm : 0 < M := by unfold M; exact_mod_cast card_pos.mpr ne
  have pos : 0 < G.Pw t w := sum_pos (fun _ _ => pow_pos hw _) hT
  have inv : 0 < G.Pw t w⁻¹ := sum_pos (fun _ _ => pow_pos (inv_pos.mpr hw) _) hT
  let y := G.Pw t w / M
  have hy : 0 < y := div_pos pos pm
  have em : y*M = G.Pw t w := div_mul_cancel₀ _ pm.ne'
  let r := y^(alpha w)/y
  have hr : 0 < r := div_pos (rpow_pos_of_pos hy _) hy
  have eq : y^(alpha w) = r*y := (div_mul_cancel₀ _ hy.ne').symm
  have b := bd w hw hw' y r hy hr eq
  have l : y^(alpha w) ≤ G.Pw t w⁻¹ / M := by
    rw [le_div_iff₀ pm,eq]
    change alpha w*r*G.Pw t w ≤ G.Pw t w⁻¹ + (alpha w-1)*r*y*M at b
    rw [← em] at b
    linarith only [b]
  have a := log_le_log (rpow_pos_of_pos hy _) l
  rw [log_rpow hy,log_div inv.ne' pm.ne'] at a
  unfold y at a
  rwa [log_div pos.ne' pm.ne'] at a
end SharpT.Graph
