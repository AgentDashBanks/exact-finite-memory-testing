import SharpT.Graph

/-! Walks along arrows of either label, and shortest walks: they repeat no vertex and
    no arrow jumps more than one step ahead along them (paper: "By shortestness no vertex
    has an arrow to a vertex more than one step further along P"). -/
noncomputable section
namespace SharpT
open Finset

namespace Graph
variable {G : Graph}

def IsWalk (G : Graph) (x : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, x (i+1) = G.a (x i) ∨ x (i+1) = G.b (x i)

/-- `m` is reachable from `t`. -/
def Conn (G : Graph) (t m : ℕ) : Prop := ∃ n x, x 0 = t ∧ x n = m ∧ G.IsWalk x n

lemma walk_mem {x : ℕ → ℕ} {n : ℕ} (hw : G.IsWalk x n) (h0 : x 0 ∈ G.V) :
    ∀ i ≤ n, x i ∈ G.V := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    rcases hw i (by omega) with h | h
    · rw [h]
      exact G.ha _ (ih (by omega))
    · rw [h]
      exact G.hb _ (ih (by omega))

/-- Cut out the stretch strictly between `i` and `j` when `x i` has an arrow to `x j`. -/
lemma splice_edge {x : ℕ → ℕ} {n i j : ℕ} (hw : G.IsWalk x n) (hij : i < j) (hjn : j ≤ n)
    (he : x j = G.a (x i) ∨ x j = G.b (x i)) :
    ∃ y, y 0 = x 0 ∧ y (i + 1 + (n - j)) = x n ∧ G.IsWalk y (i + 1 + (n - j)) := by
  refine ⟨fun k => if k ≤ i then x k else x (k - i - 1 + j), by simp, ?_, ?_⟩
  · simp only
    rw [if_neg (by omega)]
    congr 1
    omega
  · intro k hk
    simp only
    by_cases h1 : k < i
    · rw [if_pos (by omega), if_pos (by omega)]
      exact hw k (by omega)
    · by_cases h2 : k = i
      · subst h2
        rw [if_pos le_rfl, if_neg (by omega), show k + 1 - k - 1 + j = j by omega]
        exact he
      · rw [if_neg (by omega), if_neg (by omega),
          show k + 1 - i - 1 + j = (k - i - 1 + j) + 1 by omega]
        exact hw _ (by omega)

/-- Cut out a closed stretch from `x i` back to `x j = x i`. -/
lemma splice_eq {x : ℕ → ℕ} {n i j : ℕ} (hw : G.IsWalk x n) (hij : i < j) (hjn : j ≤ n)
    (he : x i = x j) :
    ∃ y, y 0 = x 0 ∧ y (i + (n - j)) = x n ∧ G.IsWalk y (i + (n - j)) := by
  refine ⟨fun k => if k < i then x k else x (k - i + j), ?_, ?_, ?_⟩
  · simp only
    by_cases h : 0 < i
    · rw [if_pos h]
    · rw [if_neg h, show 0 - i + j = j by omega, ← he, show i = 0 by omega]
  · simp only
    rw [if_neg (by omega)]
    congr 1
    omega
  · intro k hk
    simp only
    by_cases h1 : k + 1 < i
    · rw [if_pos h1, if_pos (show k < i by omega)]
      exact hw k (by omega)
    · by_cases h2 : k + 1 = i
      · rw [if_neg h1, if_pos (show k < i by omega), show k + 1 - i + j = j by omega, ← he,
          ← h2]
        exact hw k (by omega)
      · rw [if_neg h1, if_neg (show ¬ k < i by omega),
          show k + 1 - i + j = (k - i + j) + 1 by omega]
        exact hw _ (by omega)

/-- A shortest walk from `t` to `m`. -/
structure MinWalk (G : Graph) (t m n : ℕ) (x : ℕ → ℕ) : Prop where
  start : x 0 = t
  fin : x n = m
  walk : G.IsWalk x n
  min : ∀ n' < n, ∀ y : ℕ → ℕ, y 0 = t → y n' = m → ¬ G.IsWalk y n'

lemma exists_minWalk {t m : ℕ} (h : G.Conn t m) : ∃ n x, G.MinWalk t m n x := by
  classical
  have h' : ∃ n, ∃ x : ℕ → ℕ, x 0 = t ∧ x n = m ∧ G.IsWalk x n := h
  obtain ⟨x, h0, h1, h2⟩ := Nat.find_spec h'
  refine ⟨Nat.find h', x, h0, h1, h2, ?_⟩
  intro n' hn' y hy0 hy1 hy2
  exact Nat.find_min h' hn' ⟨y, hy0, hy1, hy2⟩

namespace MinWalk
variable {t m n : ℕ} {x : ℕ → ℕ} (mw : G.MinWalk t m n x)
include mw

lemma inj {i j : ℕ} (hij : i < j) (hjn : j ≤ n) : x i ≠ x j := by
  intro he
  obtain ⟨y, h0, h1, h2⟩ := splice_eq mw.walk hij hjn he
  rw [mw.start] at h0
  rw [mw.fin] at h1
  exact mw.min _ (by omega) y h0 h1 h2

lemma injOn : Set.InjOn x ↑(range (n+1)) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact mw.inj h (by omega) he
  · exact mw.inj h (by omega) he.symm

lemma edge {i j : ℕ} (hjn : j ≤ n) (he : x j = G.a (x i) ∨ x j = G.b (x i)) : j ≤ i + 1 := by
  by_contra hc
  obtain ⟨y, h0, h1, h2⟩ := splice_edge mw.walk (show i < j by omega) hjn he
  rw [mw.start] at h0
  rw [mw.fin] at h1
  exact mw.min _ (by omega) y h0 h1 h2

end MinWalk

/-- A walk avoiding `v` survives the elimination of `v`. -/
lemma walk_elim {x : ℕ → ℕ} {n v tgt : ℕ} {htgt : tgt ∈ G.V} {hne : tgt ≠ v}
    (hw : G.IsWalk x n) (hv : ∀ i ≤ n, x i ≠ v) : (G.elim v tgt htgt hne).IsWalk x n := by
  intro i hi
  have hv' := hv (i+1) (by omega)
  rcases hw i hi with h | h
  · left
    show x (i+1) = redir v tgt (G.a (x i))
    rw [← h]
    unfold redir
    rw [if_neg hv']
  · right
    show x (i+1) = redir v tgt (G.b (x i))
    rw [← h]
    unfold redir
    rw [if_neg hv']

/-- Eliminating an interior vertex of a shortest walk whose chosen label points to the
    next vertex keeps `m` reachable. -/
lemma conn_skip {t m n : ℕ} {x : ℕ → ℕ} (mw : G.MinWalk t m n x) {i tgt : ℕ}
    (h0 : 0 < i) (hin : i < n) {htgt : tgt ∈ G.V} {hne : tgt ≠ x i} (htx : tgt = x (i+1)) :
    (G.elim (x i) tgt htgt hne).Conn t m := by
  refine ⟨n - 1, fun k => if k < i then x k else x (k+1), ?_, ?_, ?_⟩
  · simp only
    rw [if_pos h0, mw.start]
  · simp only
    rw [if_neg (by omega), show n - 1 + 1 = n by omega, mw.fin]
  · intro k hk
    simp only
    by_cases h1 : k + 1 < i
    · rw [if_pos h1, if_pos (show k < i by omega)]
      have hv : x (k+1) ≠ x i := mw.inj h1 (by omega)
      rcases mw.walk k (by omega) with h | h
      · left
        show x (k+1) = redir (x i) tgt (G.a (x k))
        rw [← h]
        unfold redir
        rw [if_neg hv]
      · right
        show x (k+1) = redir (x i) tgt (G.b (x k))
        rw [← h]
        unfold redir
        rw [if_neg hv]
    · by_cases h2 : k + 1 = i
      · rw [if_neg h1, if_pos (show k < i by omega), h2, ← htx]
        rcases mw.walk k (by omega) with h | h
        · left
          show tgt = redir (x i) tgt (G.a (x k))
          rw [← h, h2]
          unfold redir
          rw [if_pos rfl]
        · right
          show tgt = redir (x i) tgt (G.b (x k))
          rw [← h, h2]
          unfold redir
          rw [if_pos rfl]
      · rw [if_neg h1, if_neg (show ¬ k < i by omega)]
        have hv : x (k+1+1) ≠ x i := (mw.inj (show i < k+1+1 by omega) (by omega)).symm
        rcases mw.walk (k+1) (by omega) with h | h
        · left
          show x (k+1+1) = redir (x i) tgt (G.a (x (k+1)))
          rw [← h]
          unfold redir
          rw [if_neg hv]
        · right
          show x (k+1+1) = redir (x i) tgt (G.b (x (k+1)))
          rw [← h]
          unfold redir
          rw [if_neg hv]

end Graph
end SharpT
