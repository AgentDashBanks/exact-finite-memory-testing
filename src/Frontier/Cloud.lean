import Frontier.Attain
import Frontier.Cut
noncomputable section
namespace SharpT.Frontier
open Real Finset
abbrev Point := ℝ × ℝ
def blockPoint (x : ℝ) (s : Word) (n : ℕ) : Point :=
  (log (gain s x⁻¹ n)/n, log (gain s x n)/n)
def cloud (x : ℝ) (m : ℕ) : Set Point :=
  {y | ∃ n, 0 < n ∧ n ≤ m ∧ ∃ s, Lad s ∧ Live s n ∧ blockPoint x s n=y}
def cross (y w : Point) := (w.1*y.2-y.1*w.2)/(w.1-y.1)
def candidates (S : Set Point) : Set ℝ :=
  Prod.snd '' {y ∈ S | y.1 ≤ 0} ∪
    (fun q : Point × Point => cross q.1 q.2) ''
      {q ∈ S ×ˢ S | q.1.1 < 0 ∧ 0 < q.2.1}
def best (x : ℝ) (m : ℕ) := sSup (candidates (cloud x m))

variable {x : ℝ} {s : Word} {n m : ℕ} {y : Point}
lemma unit_mem (xp : 0 < x) (hm : 0 < m) : (-log x,log x) ∈ cloud x m := by
  refine ⟨1,one_pos,hm,id,fun _ => le_rfl,fun _ h _ => h,?_⟩
  have z (v : ℝ) : Z id v 1=1 := by rw [recur _ one_pos]; simp [part]
  simp [blockPoint,gain,z,log_inv]
lemma unit_score (xl : 2 ≤ x) (hm : 0 < m) : log x ∈ candidates (cloud x m) :=
  Or.inl ⟨_,⟨unit_mem (by linarith) hm,neg_nonpos.mpr (log_nonneg (by linarith))⟩,rfl⟩

lemma word_eq {t : Word} (e : ∀ i ≤ n, s i=t i) (v : ℝ) : Z s v n = Z t v n := by
  have d : paths s 0 n=paths t 0 n := by
    ext b
    rw [mem_paths,mem_paths]
    unfold IsPath
    by_cases h : b ⊆ Icc 0 n
    · simp only [h,true_and]
      congr! 4 with j hj
      all_goals try rw [e j (mem_Icc.mp (h hj)).2]
    · simp [h]
  rw [Z,Z,d]

lemma finite_cloud (x : ℝ) (m : ℕ) : (cloud x m).Finite := by
  let F := Fin (m+1)
  let decode := fun (u : F → F) (i : ℕ) => if h : i < m+1 then (u ⟨i,h⟩).val else 0
  let f := fun a : F × (F → F) => blockPoint x (decode a.2) a.1
  apply (Set.finite_range f).subset
  rintro _ ⟨n,hn,h,s,hs,_,rfl⟩
  let u : F → F := fun j => ⟨s j, lt_of_le_of_lt (hs _) j.isLt⟩
  refine ⟨(⟨n,by omega⟩,u),?_⟩
  change blockPoint x (decode u) n = _
  have e : ∀ j ≤ n, decode u j = s j := fun j hj => by simp [decode,u,show j < m+1 by omega]
  unfold blockPoint gain
  rw [word_eq e,word_eq e]
lemma has_max {S : Set ℝ} (h : S.Finite) (n : S.Nonempty) : ∃ a, IsGreatest S a := by
  classical
  obtain ⟨a,ha,l⟩ := exists_max_image h.toFinset id (by simpa using n)
  exact ⟨a,by simpa using ha,fun y hy => l y (by simpa using hy)⟩
lemma greatest (xl : 2 ≤ x) (hm : 0 < m) : IsGreatest (candidates (cloud x m)) (best x m) := by
  have h := finite_cloud x m
  have d : (candidates (cloud x m)).Finite :=
    ((h.sep _).image _).union (((h.prod h).sep _).image _)
  obtain ⟨r,h⟩ := has_max d ⟨_,unit_score xl hm⟩
  unfold best
  rw [h.csSup_eq]
  exact h

lemma modest (xl : 2 ≤ x) (hs : Lad s) (live : Live s n) :
    Z s x⁻¹ n ≤ x^n := by
  have xp : 0 < x := by linarith
  have z := inv_pos.mpr xp
  have zh : x⁻¹ ≤ 1/2 := by rw [one_div]; exact (inv_le_inv₀ xp (by norm_num : (0:ℝ)<2)).mpr xl
  induction n with
  | zero => simp
  | succ n ih =>
    have l := live_le live (Nat.le_succ n)
    have u := tail_cap l z.le zh (s (n+1))
    rw [← recur _ (by omega : 0 < n+1)] at u
    have a := Z_nonneg (s:=s) (n:=n+1) z.le
    rw [pow_succ]
    nlinarith only [u,ih l,mul_le_mul_of_nonneg_right zh a,
      mul_le_mul_of_nonneg_left xl (pow_pos xp n).le]

lemma box (xl : 2 ≤ x) (h : y ∈ cloud x m) :
    0 ≤ y.2 ∧ y.2 ≤ 2*log x ∧ y.2 ≤ 2*log x + y.1 := by
  obtain ⟨n,hn,_,s,hs,live,rfl⟩ := h
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have xp : 0 < x := by linarith
  have z := inv_pos.mpr xp
  have a := Z_pos live z.le
  have b := Z_pos live xp.le
  have u := log_le_log a (modest xl hs live)
  rw [log_pow] at u
  have l : 1 ≤ Z s x⁻¹ n := by
    clear u a b np hn
    induction n with
    | zero => simp
    | succ i ih => exact (ih (by omega) (live_le live (Nat.le_succ i))).trans (up (live _ (by omega) le_rfl) z.le)
  have d : Z s x⁻¹ n ≤ Z s x n := sum_le_sum fun _ _ =>
    pow_le_pow_left₀ z.le ((inv_le_one_of_one_le₀ (by linarith : 1 ≤ x)).trans (by linarith)) _
  simp only [blockPoint,gain,inv_inv,log_mul (pow_pos xp n).ne' a.ne',
    log_mul (pow_pos z n).ne' b.ne',log_pow,log_inv]
  refine ⟨div_nonneg (add_nonneg (mul_nonneg np.le (log_nonneg (by linarith))) (log_nonneg l)) np.le,
    (div_le_iff₀ np).mpr (by linarith),?_⟩
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ np]
  linarith [log_le_log a d]
end SharpT.Frontier
