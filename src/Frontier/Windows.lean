import Frontier.Support
import SharpT.Weighted
noncomputable section
namespace SharpT.Frontier
open Finset Real
abbrev Word := ℕ → ℕ
def Live (s : Word) (n : ℕ) := ∀ i, 0 < i → i ≤ n → 0 < s i
def Z (s : Word) (v : ℝ) (n : ℕ) :=
  ∑ b ∈ paths s 0 n, v^(n+1-b.card)
def part (s : Word) (v : ℝ) (n w : ℕ) :=
  ∑ k ∈ range n, if 0 ≤ k ∧ n ≤ k+w then v^(n-1-k)*Z s v k else 0
variable {s : Word} {n w : ℕ} {v : ℝ}

lemma recur (v : ℝ) {t : ℕ} (h0t : 0 < t) :
    Z s v t = part s v t (s t) := by
  classical
  have e : paths s 0 t = ((range t).filter (fun k => 0 ≤ k ∧ t ≤ k + s t)).biUnion
      (fun k => (paths s 0 k).image (insert t)) := by
    ext b
    simp only [mem_paths, top_iff h0t, mem_biUnion, mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨k, h1, h2, h3, b', hb', rfl⟩
      exact ⟨k, ⟨h2, h1, h3⟩, b', hb', rfl⟩
    · rintro ⟨k, ⟨h2, h1, h3⟩, b', hb', rfl⟩
      exact ⟨k, h1, h2, h3, b', hb', rfl⟩
  have notin : ∀ k < t, ∀ b' ∈ paths s 0 k, t ∉ b' := by
    intro k hk b' hb' ht
    have := (mem_paths.mp hb').mem_Icc ht
    omega
  unfold Z part
  rw [e, sum_biUnion, ← sum_filter]
  · apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp (mem_filter.mp hk).1
    have inj : Set.InjOn (insert t : Finset ℕ → Finset ℕ) ↑(paths s 0 k) := by
      intro x hx y hy hxy
      exact insert_cancel (notin k hk' x hx) (notin k hk' y hy) hxy
    rw [sum_image inj, Z,mul_sum]
    apply sum_congr rfl
    intro b hb
    have card := card_le_card (mem_paths.mp hb).1
    simp at card
    rw [card_insert_of_not_mem (notin k hk' b hb),← pow_add]
    congr 1
    omega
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


@[simp] lemma Z0 : Z s v 0 = 1 := by simp [Z,paths_self]
@[simp] lemma part0 : part s v n 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  exact if_neg (by have := mem_range.mp hi; omega)
@[simp] lemma zero_part : part s v 0 w = 0 := by simp [part]

lemma next : part s v (n+1) (w+1) = Z s v n + v * part s v n w := by
  unfold part
  rw [sum_range_succ,add_comm,mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
  rw [if_pos (by omega)]
  congr 1
  apply sum_congr rfl
  intro k hk
  have lt := mem_range.mp hk
  split_ifs <;> try omega
  · rw [show n-k=n-1-k+1 by omega,pow_succ]
    ring
  · ring

lemma Z_nonneg (hv : 0 ≤ v) : 0 ≤ Z s v n := sum_nonneg fun _ _ => pow_nonneg hv _
lemma part_nn (hv : 0 ≤ v) : 0 ≤ part s v n w := by
  apply sum_nonneg
  intro i _
  split
  · exact mul_nonneg (pow_nonneg hv _) (Z_nonneg hv)
  exact le_rfl
lemma live_le (h : Live s n) {m : ℕ} (e : m ≤ n) : Live s m :=
  fun i a b => h i a (b.trans e)
lemma up (h : 0 < s (n+1)) (hv : 0 ≤ v) : Z s v n ≤ Z s v (n+1) := by
  rw [recur v (by omega : 0 < n+1),show s (n+1)=s (n+1)-1+1 by omega,next]
  exact le_add_of_nonneg_right (mul_nonneg hv (part_nn hv))
lemma Z_pos (h : Live s n) (hv : 0 ≤ v) : 0 < Z s v n := by
  induction n with
  | zero => simp
  | succ n ih => exact (ih (live_le h (by omega))).trans_le (up (h _ (by omega) le_rfl) hv)
lemma tail_cap (h : Live s n) (hv : 0 ≤ v) (hv' : v ≤ 1/2) (w : ℕ) :
    (1-v) * part s v (n+1) w ≤ Z s v n := by
  induction n generalizing w with
  | zero =>
    cases w
    · simp
    rw [next,zero_part,Z0]
    linarith
  | succ n ih =>
    cases w with
    | zero => rw [part0,mul_zero]; exact Z_nonneg hv
    | succ w =>
      rw [next]
      have b := (ih (live_le h (by omega)) w).trans (up (h _ (by omega) le_rfl) hv)
      linarith only [mul_le_mul_of_nonneg_left b hv]
lemma window (h : Live s (n+3)) (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hs : 3 ≤ s (n+3)) :
    (1+v*(1-v^2))*Z s v (n+2) ≤ Z s v (n+3) := by
  have b := tail_cap (live_le h (show n ≤ n+3 by omega)) hv hv' (s (n+2)-1)
  have g := up (h (n+1) (by omega) (by omega)) hv
  have p := h (n+2) (by omega) (by omega)
  have l : (1-v^2)*Z s v (n+2) ≤ Z s v (n+1)+v*Z s v n := by
    rw [recur v (by omega : 0 < n+2),show s (n+2)=s (n+2)-1+1 by omega,next]
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ v*(1+v) by positivity),
      mul_le_mul_of_nonneg_left g (sq_nonneg v)]
  rw [recur v (by omega : 0 < n+3),show s (n+3)=(s (n+3)-3)+1+1+1 by omega,next,next,next]
  linarith only [mul_le_mul_of_nonneg_left l hv,
      mul_nonneg (show 0 ≤ v^3 by positivity) (part_nn (s:=s) (n:=n) (w:=s (n+3)-3) hv)]

lemma part_eq (s : Word) (v : ℝ) (n w : ℕ) :
    part s v n w = Z (Function.update s n w) v n ∨ n=0 := by
  by_cases e : n=0
  · exact Or.inr e
  left
  rw [recur v (by omega : 0 < n),Function.update_self]
  unfold part
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  have a : paths s 0 i = paths (Function.update s n w) 0 i := by
    ext b
    rw [mem_paths,mem_paths]
    unfold IsPath
    by_cases u : b ⊆ Icc 0 i
    · simp only [u,true_and]
      congr! 4 with j hj
      all_goals try have := (mem_Icc.mp (u hj)).2; rw [Function.update_of_ne (by omega : j ≠ n)]
    · simp [u]
  simp only [Z,a]

end SharpT.Frontier
