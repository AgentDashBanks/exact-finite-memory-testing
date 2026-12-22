import Frontier.Windows
import SharpT.Counter
noncomputable section
namespace SharpT.Frontier.Limited
open Grade Finset Real Graph

def fall (m : Word) (i : ℕ) := i-m i
def backSum (m : Word) (f : ℕ → ℝ) (i : ℕ) := acc f i - acc f (fall m i)
lemma acc_fall (f : ℕ → ℝ) (m : Word) (i : ℕ) : acc f (fall m i) = acc f i - backSum m f i := by
  unfold backSum; ring
def stepC (L : ℕ) (m : Word) (input b : Bool) (i : ℕ) :=
  if input=b then code b (fall m i)
  else if i=L then code (!b) L else code b (i+1)

def move (L : ℕ) (m : Word) (input : Bool) (x : ℕ) := stepC L m input (read x) (rung L x)

lemma move_mem {N L : ℕ} (h : 2*(L+1) ≤ N) (m : Word) (b : Bool) (x : ℕ) :
    move L m b x ∈ range N := by
  rw [mem_range]
  unfold move stepC code fall rung
  split_ifs <;> omega

def counter (N L : ℕ) (m : Word) (h : 2*(L+1) ≤ N) : Graph :=
  ⟨range N, move L m true, move L m false,
    fun x _ => move_mem h m true x, fun x _ => move_mem h m false x⟩

variable (A B : ℕ → ℝ) (L : ℕ)
lemma same (m : Word) (i : ℕ) (θ b : Bool) (hi : i ≤ L) :
    pot A B L θ (stepC L m b b i) =
    value A B L (decide (b=θ)) (fall m i) := by
  rw [stepC, if_pos rfl, pcode _ _ _ _ _ (by unfold fall; omega)]

lemma other (m : Word) (i : ℕ) (θ b : Bool) (hi : i ≤ L) :
    pot A B L θ (stepC L m (!b) b i) =
    value A B L (decide (b=θ)) (i+1) := by
  rw [stepC, if_neg (by cases b <;> decide)]
  by_cases h : i=L
  · subst i
    rw [if_pos rfl,pcode _ _ _ _ _ le_rfl]
    cases θ <;> cases b <;> simp [value,acc_next] <;> ring
  · rw [if_neg h,pcode _ _ _ _ _ (by omega)]

variable {p : ℝ} {m : Word}

lemma point {a : ℝ} (ha : 0 ≤ a) (hA : 0 < A L) (hB : 0 ≤ B L)
    (ca : ∀ i, i ≤ L → (1-p)*A i - p*backSum m A i ≤ a)
    (cb : ∀ i, i ≤ L → p ≤ p*B i - (1-p)*backSum m B i)
    (θ b : Bool) (i : ℕ) (hi : i ≤ L) :
    (if b=θ then (0:ℝ) else 1) * (p*A L) +
    (p * pot A B L θ (stepC L m θ b i) +
    (1-p) * pot A B L θ (stepC L m (!θ) b i)) -
    value A B L (decide (b=θ)) i ≤ a * B L := by
  by_cases h : b=θ
  · subst b
    rw [same _ _ _ _ _ _ _ hi,other _ _ _ _ _ _ _ hi]
    simp only [if_true,decide_true,value,acc_next,acc_fall]
    linarith [mul_le_mul_of_nonneg_right (ca i hi) hB]
  · have e : θ = !b := by cases θ <;> cases b <;> simp_all
    have e' : (!θ) = b := by simp [e]
    have aux : pot A B L θ (stepC L m θ b i) = value A B L (decide (b=θ)) (i+1) := by
      rw [show stepC L m θ b i = stepC L m (!b) b i by rw [e]]
      exact other A B L m i θ b hi
    rw [aux,e',same _ _ _ _ _ _ _ hi]
    simp only [h,if_false,decide_false,value,acc_next,acc_fall,Bool.false_eq_true]
    linarith [mul_le_mul_of_nonneg_right (cb i hi) hA.le, mul_nonneg ha hB]

theorem attain {N : ℕ} (h : 2*(L+1) ≤ N) (hp : 1/2 < p) (hp1 : p < 1)
    {a : ℝ} (ha : 0 ≤ a) (hA : 0 < A L) (hB : 0 ≤ B L)
    (ca : ∀ i, i ≤ L → (1-p)*A i - p*backSum m A i ≤ a)
    (cb : ∀ i, i ≤ L → p ≤ p*B i - (1-p)*backSum m B i) :
    OPT p N ≤ a*B L/(p*A L) := by
  let G := counter N L m h
  have hn : G.V.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  have hpos : 0 < p := by linarith
  have hden := mul_pos hpos hA
  have opt : OPT p N ≤ G.ED p read := by
    apply csInf_le
    · refine ⟨exp (-bnd p N), ?_⟩
      rintro e ⟨D, hD, g, rfl⟩
      have := ED_ge (card_pos.mp (by omega) : D.V.Nonempty) hp hp1 g
      rwa [hD] at this
    · exact ⟨G,card_range N,read,rfl⟩
  apply opt.trans
  apply drift_bound hpos hp1 hn read (fun θ x => pot A B L θ x / (p*A L))
  intro θ x _
  have k := point A B L ha hA hB ca cb θ (read x) (rung L x) (min_le_right _ _)
  have k' :
      (if read x=θ then (0:ℝ) else 1) * (p*A L) +
      (∑ c : Bool, Pin p θ c * pot A B L θ (G.lbl c x)) - pot A B L θ x ≤ a * B L := by
    cases θ <;> simp only [Fintype.sum_bool,Pin,pc,Graph.lbl,G,counter,move,
      Bool.not_true,Bool.not_false,if_true,if_false,Bool.false_eq_true] at k ⊢ <;>
      unfold pot at * <;> linarith
  simp only [← mul_div_assoc]
  rw [le_div_iff₀ hden, sub_mul, add_mul, sum_mul]
  simpa only [div_mul_cancel₀ _ hden.ne'] using k'

end SharpT.Frontier.Limited
