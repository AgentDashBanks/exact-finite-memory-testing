import Frontier.Pin
import Frontier.Law
noncomputable section
namespace SharpT.Frontier
open Finset Real
variable {n i : ℕ} {s : Word} {l : Label} {x b C : ℝ}
lemma Pnn {v : ℝ} (hv : 0 ≤ v) : 0 ≤ P s l v n :=
  sum_nonneg fun _ _ => pow_nonneg hv _

lemma add_pin (law : Law x b C) {U V : ℝ} (u : 0 ≤ U) (v : 0 ≤ V) (j : ℕ) :
    C^n*U^b*(x^j)^(1-b)+C^n*V^b*(x^j)^(1-b) ≤
    C^n*(U+V)^b*(x^(j+1))^(1-b) := by
  have h := mix_add law.bp law.bl u v (pow_nonneg (by linarith [law.x2] : 0 ≤ x) j)
    (pow_nonneg (by linarith [law.x2] : 0 ≤ x) j)
  have cl := law.cl
  have xl := law.x2
  have xp : 0 < x := by linarith
  rw [mul_assoc,mul_assoc (C^n),← mul_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rpow_le_rpow (by positivity) (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left xl (pow_nonneg xp.le j)]) (sub_nonneg.mpr law.bl.le)

lemma inflate (law : Law x b C) {A B : ℝ} {m k j : ℕ} (mn : m ≤ n) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : A ≤ C^m * B^b * (x^j)^(1-b)) :
    x⁻¹^k*A ≤ C^n * (x^k*B)^b * (x^j)^(1-b) := by
  have cl := law.cl
  have xl : 1 ≤ x := by linarith [law.x2]
  have xp : 0 < x := by linarith
  have cp : 0 < C := by linarith
  apply (mul_le_of_le_one_left ha (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ xl))).trans
  apply h.trans
  have bl := law.bp
  have g := le_mul_of_one_le_left hb (one_le_pow₀ (n:=k) xl)
  gcongr <;> assumption

set_option maxHeartbeats 700000 in
theorem mixed (law : Law x b C) (s : Word) (hs : Lad s) (l : Label) (n : ℕ) :
    P s l x⁻¹ n ≤ C^n*(P s l x n)^b*(x^(sites l n).card)^(1-b) := by
  have xp : 0 < x := by linarith [law.x2]
  have cp := zero_lt_one.trans_le law.cl
  induction n using Nat.strong_induction_on generalizing s l with
  | _ n ih =>
  induction h : (sites l n).card generalizing s l with
  | zero =>
    have e := card_eq_zero.mp h
    rw [pow_zero,one_rpow,mul_one]
    by_cases live : Live s n
    · rw [flat e,flat e]
      exact law.bound n s hs live
    unfold Live at live
    push_neg at live
    obtain ⟨i,hi,hn,hz⟩ := live
    have iz : s i=0 := by omega
    rcases hn.eq_or_lt with a|a
    · subst i
      simp only [P,dead_top iz hi,sum_empty]
      positivity
    have eq (v : ℝ) : P s l v n =
        v^(if l i then 0 else 1 : ℕ)*P (skipS s i) (l ∘ skipE i) v (n-1) := by
      rw [← skipped hi a,dead_paths iz hi]; rfl
    have u := ih (n-1) (by omega) _ (lad_skip hs i) (l ∘ skipE i)
    have se : (sites (l ∘ skipE i) (n-1)).card=0 := by
      rw [← card_image_of_injective _ (skipE_strictMono i).injective]
      change (((Ioo 0 (n-1)).filter (fun k => l (skipE i k)=true)).image _).card=0
      rw [transport hi a (fun k => l k=true)]
      change ((sites l n).erase i).card=0
      simp [e]
    rw [se] at u
    rw [eq,eq]
    simpa only [pow_zero,one_rpow,mul_one] using
      (inflate (n:=n) (k:=if l i then 0 else 1) law (by omega) (Pnn (by positivity)) (Pnn xp.le) u)
  | succ j ihj =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (sites l n).card by omega)
    obtain ⟨h0,h1⟩ := mem_Ioo.mp (mem_filter.mp hi).1
    have hl := (mem_filter.mp hi).2
    have ev : sites (Function.update l i false) n = (sites l n).erase i := by
      ext k
      by_cases a : k=i
      · simp [sites,a]
      · simp [sites,a]
    have k1 := ihj _ (lad_visit hs i) _ (show (sites (Function.update l i false) n).card=j by
      rw [ev,card_erase_of_mem hi,h]; omega)
    have k2 := ih (n-1) (by omega) _ (lad_skip hs i) (l ∘ skipE i)
    have se : (sites (l ∘ skipE i) (n-1)).card=j := by
      rw [← card_image_of_injective _ (skipE_strictMono i).injective]
      change (((Ioo 0 (n-1)).filter (fun k => l (skipE i k)=true)).image _).card=j
      rw [transport h0 h1 (fun k => l k=true)]
      change ((sites l n).erase i).card=j
      rw [card_erase_of_mem hi,h]; omega
    rw [se] at k2
    have eq (v : ℝ) : P s l v n =
        v * P (visitS s i) (Function.update l i false) v n +
        P (skipS s i) (l ∘ skipE i) v (n-1) := by
      have a := skipped (s:=s) (l:=l) h0 h1 v
      simp only [hl,↓reduceIte,pow_zero,one_mul] at a
      rw [← visited h0 h1 hl,← a,sum_filter_add_sum_filter_not]; rfl
    rw [eq,eq]
    have u := inflate (n:=n) (k:=1) law le_rfl (Pnn (by positivity)) (Pnn xp.le) k1
    simp only [pow_one] at u
    have v := inflate (n:=n) (k:=0) law (by omega) (Pnn (by positivity)) (Pnn xp.le) k2
    simp only [pow_zero,one_mul] at v
    exact (add_le_add u v).trans (add_pin law (mul_nonneg xp.le (Pnn xp.le)) (Pnn xp.le) j)
end SharpT.Frontier
