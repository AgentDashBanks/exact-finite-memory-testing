import Frontier.Avoid
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {s' : Word} {p q a r c D : ℝ}
def dropLog (M : ℕ → ℝ) (i : ℕ) := log (M i) - log (M (i+1))

lemma smallMass (hs : Lad s') (hp : 0<p) (hq : 0<q) (ab : p+q=1) (hx : p*x=q) :
    let M := track s' p q x
    (∀ i, 0 < M i) ∧ M 0=1 ∧ M 1=1 ∧
    (∀ i, p^i*Z s' x i ≤ M (i+1)) ∧
    (∀ i, 0 ≤ dropLog M i) ∧
    (∀ i, 0 < i → p*q^(s' i) ≤ dropLog M i ∧
      M (i+1) + p*q^(s' i)*M (i-s' i) = M i) := by
  let M := track s' p q x
  have xp : 0<x := pos_of_mul_pos_right (by rwa [hx]) hp.le
  have pos (i : ℕ) : 0 < M i := by
    induction i with
    | zero => exact one_pos
    | succ i ih =>
      change 0<q*M i+p*p^i*Z s' x i
      have := Z_nonneg (s:=s') (n:=i) xp.le
      positivity
  have recu (i : ℕ) : M (i+1) = q*M i + p*(p^i*Z s' x i) := by
    unfold M; rw [track];ring
  have one : M 1=1 := by rw [recu];change q*1+_=1;simp;linarith
  have law (i : ℕ) (hi : 0 < i) :
      p^i*Z s' x i + q^(s' i)*M (i-s' i) = M i := by
    rw [recur _ hi]; exact mass_id hx (hs i)
  have below (i : ℕ) : p^i*Z s' x i ≤ M i := by
    rcases Nat.eq_zero_or_pos i with e|e
    · simp [e,M,track]
    linarith only [law i e,mul_pos (pow_pos hq (s' i)) (pos (i-s' i))]
  have anti : Antitone M := by
    apply antitone_nat_of_succ_le
    intro i
    rw [recu]
    linarith only [mul_le_mul_of_nonneg_left (below i) hp.le,congrArg (· * M i) ab]
  refine ⟨pos,rfl,one,?_,?_,?_⟩
  · intro i
    change _ ≤ M (i+1)
    rw [recu]
    linarith only [mul_le_mul_of_nonneg_left (below i) hq.le,congrArg (· * (p^i*Z s' x i)) ab]
  · exact fun i => sub_nonneg.mpr (log_le_log (pos _) (anti (by omega)))
  intro i hi
  have e : M (i+1) + p*q^(s' i)*M (i-s' i) = M i := by
    rw [recu];linear_combination p*law i hi + M i*ab
  refine ⟨?_,e⟩
  have l := log_le_sub_one_of_pos (div_pos (pos (i+1)) (pos i))
  rw [log_div (pos _).ne' (pos _).ne'] at l
  have u : M (i+1)/M i ≤ 1-p*q^(s' i) := by
    rw [div_le_iff₀ (pos i)]
    linarith only [e,mul_le_mul_of_nonneg_left (anti (Nat.sub_le i (s' i))) (show 0≤p*q^(s' i) by positivity)]
  change p*q^(s' i) ≤ log (M i)-log (M (i+1))
  linarith

lemma tangent {w v u t : ℝ} (hw : 0<w) (hv : 0<v) (hu : 0<u) (ht : 0<t)
    (e : w+v=1) (e' : u+t=1) :
    log u-log w ≤ -(v/w)*(log t-log v) := by
  have a := log_le_sub_one_of_pos (div_pos hu hw)
  have b := log_le_sub_one_of_pos (div_pos ht hv)
  rw [log_div hu.ne' hw.ne'] at a
  have g := (le_div_iff₀ hw).mp (show log u-log w+1 ≤ u/w by linarith)
  rw [log_div ht.ne' hv.ne'] at b
  rw [← neg_div,div_mul_eq_mul_div,le_div_iff₀ hw]
  have l := (le_div_iff₀ hv).mp (show log t-log v+1 ≤ t/v by linarith)
  linarith

end SharpT.Frontier.Integers
