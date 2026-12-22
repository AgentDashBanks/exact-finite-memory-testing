import SharpT.RecTree
import Frontier.Law
noncomputable section
namespace SharpT.Graph
open Finset Real Frontier
def Power (G : Graph) (t m : ℕ) : Prop :=
  ∀ {x b C : ℝ}, Law x b C →
    G.Pw t x⁻¹ ≤ C^G.V.card*(G.Pw t x)^b*(x^(G.V.card-1)*G.Pw m x⁻¹)^(1-b)

namespace PowerProof
def Claim (n : ℕ) : Prop :=
  ∀ G : Graph, G.V.card = n → ∀ t m, t ∈ G.V → m ∈ G.V → (G.trees t).Nonempty →
    G.Conn t m → (G.trees m).Nonempty ∧ G.Power t m

lemma same_root (G : Graph) (t : ℕ) (hT : (G.trees t).Nonempty) : G.Power t t := by
  intro x b C law
  have xl : 1 ≤ x := by linarith [law.x2]
  have xp : 0 < x := by linarith
  have cp := zero_lt_one.trans_le law.cl
  have p : 0 < G.Pw t x⁻¹ := sum_pos (fun _ _ => by positivity) hT
  have a : G.Pw t x⁻¹ ≤ G.Pw t x := sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (by positivity) ((inv_le_one_of_one_le₀ xl).trans xl) _
  have h := law.bp
  have k := sub_pos.mpr law.bl
  have y := p.trans_le a
  calc
    _ = 1*(G.Pw t x⁻¹)^b*(G.Pw t x⁻¹)^(1-b) := by
      rw [one_mul,← rpow_add p,show b+(1-b)=1 by ring,rpow_one]
    _ ≤ _ := by
      have u := one_le_pow₀ (n:=G.V.card) law.cl
      have v := le_mul_of_one_le_left p.le (one_le_pow₀ (n:=G.V.card-1) xl)
      gcongr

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



lemma branch_bound (c : Bool) {x b C : ℝ} (law : Law x b C) :
    (∑ S ∈ G.br t v c, x⁻¹ ^ S.card) ≤
      C^G.V.card * (∑ S ∈ G.br t v c, x ^ S.card)^b *
      (x^(G.V.card-1)*(∑ S ∈ G.br m v c, x⁻¹ ^ S.card))^(1-b) := by
  have xl : 1 ≤ x := by linarith [law.x2]
  have xp : 0 < x := by linarith
  have cp := zero_lt_one.trans_le law.cl
  by_cases hl : G.lbl c v = v
  · rw [br_loop hv hvt hl,br_loop hv hvm hl]
    simp [zero_rpow law.bp.ne']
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
    have bound := bd law
    have ep (u : ℝ) (r : ℕ) (hvr : v ≠ r) :
        ∑ S ∈ G.br r v c, u ^ S.card = (if c then u else 1) * G'.Pw r u := by
      rw [br_elim hv hvr h1 hl, sum_image (lift_injOn c hvG)]
      unfold Pw
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [card_lift c (notin r S hS)]
      cases c <;> simp [pow_succ,mul_comm]
    rw [ep _ t hvt,ep _ t hvt,ep _ m hvm]
    have lo : (if c then x⁻¹ else 1) ≤ 1 := by split; exact inv_le_one_of_one_le₀ xl; exact le_rfl
    have hi : 1 ≤ (if c then x else 1) := by split <;> linarith
    have tx := G'.Pw_nonneg t xp.le
    have mz := G'.Pw_nonneg m (inv_pos.mpr xp).le
    apply (mul_le_of_le_one_left (G'.Pw_nonneg t (inv_pos.mpr xp).le) lo).trans
    apply bound.trans
    have l1 := le_mul_of_one_le_left tx hi
    have l2 : x^(G'.V.card-1)*G'.Pw m x⁻¹ ≤ x^(G.V.card-1)*((if c then x⁻¹ else 1)*G'.Pw m x⁻¹) := by
      have p := card_pos.mpr (show G'.V.Nonempty from ⟨t,ht'⟩)
      rw [← mul_assoc,show G.V.card-1=G'.V.card-1+1 by omega,pow_succ,mul_assoc (x^(G'.V.card-1))]
      apply mul_le_mul_of_nonneg_right _ mz
      apply le_mul_of_one_le_right (by positivity)
      split
      · rw [mul_inv_cancel₀ xp.ne']
      · rwa [mul_one]
    have hb := law.bp
    have hk := sub_pos.mpr law.bl
    have l0 := pow_le_pow_right₀ law.cl (show G'.V.card ≤ G.V.card by omega)
    exact mul_le_mul (mul_le_mul l0 (rpow_le_rpow tx l1 hb.le) (by positivity) (by positivity))
      (rpow_le_rpow (by positivity) l2 hk.le) (by positivity) (by have := tx.trans l1; positivity)
  · have he : G.br t v c = ∅ := by
      rw [br_elim hv hvt h1 hl, not_nonempty_iff_eq_empty.mp hT', image_empty]
    rw [he,sum_empty,sum_empty]
    have : 0 ≤ ∑ S ∈ G.br m v c, x⁻¹ ^ S.card := sum_nonneg fun _ _ => by positivity
    positivity

theorem elim_case (hT : (G.trees t).Nonempty) : (G.trees m).Nonempty ∧ G.Power t m := by
  constructor
  · obtain ⟨S, hS⟩ := hT
    have hne : (G.br t v (decide (v ∈ S))).Nonempty := ⟨S, mem_filter.mpr ⟨hS, rfl⟩⟩
    obtain ⟨S2, hS2⟩ := branch_nonempty ih hn ht hm hv hvt hvm hconn _ hne
    exact ⟨S2, (mem_filter.mp hS2).1⟩
  · intro x b C law
    have b1 := branch_bound ih hn ht hm hv hvt hvm hconn true law
    have b0 := branch_bound ih hn ht hm hv hvt hvm hconn false law
    have xp : 0 < x := by linarith [law.x2]
    have cp := zero_lt_one.trans_le law.cl
    unfold Pw
    rw [trees_split (G := G) t v (fun S => x⁻¹ ^ S.card),
      trees_split (G := G) t v (fun S => x ^ S.card),
      trees_split (G := G) m v (fun S => x⁻¹ ^ S.card),mul_add (x^(G.V.card-1))]
    apply (add_le_add b1 b0).trans
    rw [mul_assoc,mul_assoc (C^G.V.card),← mul_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mix_add law.bp law.bl <;> first | exact sum_nonneg fun _ _ => by positivity |
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
end step
end PowerProof
end SharpT.Graph
