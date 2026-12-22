import SharpT.Drift
import SharpT.Profiles

/-! Explicit deterministic counter. Odd sizes have a duplicate boundary state
    whose successors use the ordinary encoding. -/
noncomputable section
namespace SharpT.Grade
open Finset Real Graph
def code (b : Bool) (i : ℕ) := 2*i + if b then 0 else 1
def read (x : ℕ) : Bool := decide (x%2 = 0)
def rung (L x : ℕ) := min (x/2) L

lemma decode (b : Bool) (i : ℕ) : read (code b i) = b := by
  cases b <;> simp [read,code]
lemma index {L i : ℕ} (b : Bool) (h : i ≤ L) : rung L (code b i) = i := by
  cases b <;> simp [rung,code] <;> omega

def stepC (L m : ℕ) (input b : Bool) (i : ℕ) :=
  if input=b then code b (down m i)
  else if i=L then code (!b) L else code b (i+1)

def move (L m : ℕ) (input : Bool) (x : ℕ) := stepC L m input (read x) (rung L x)

lemma move_mem {N L : ℕ} (h : 2*(L+1) ≤ N) (m : ℕ) (b : Bool) (x : ℕ) :
    move L m b x ∈ range N := by
  rw [mem_range]
  unfold move stepC code down rung
  split_ifs <;> omega

def counter (N L m : ℕ) (h : 2*(L+1) ≤ N) : Graph :=
  ⟨range N, move L m true, move L m false,
    fun x _ => move_mem h m true x, fun x _ => move_mem h m false x⟩

def acc (f : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, f j
lemma acc_next (f : ℕ → ℝ) (i : ℕ) : acc f (i+1) = acc f i + f i :=
  sum_range_succ _ _
lemma acc_back (f : ℕ → ℝ) (m i : ℕ) : acc f (down m i) = acc f i - back m f i := by
  match i with
  | 0 => simp [down,back]
  | 1 => simp [down,back,acc_next]
  | k+2 =>
    by_cases h : k+2 ≤ m
    · simp [down,back,h,acc_next]
      ring
    · simp [down,back,h,acc_next]

variable (A B : ℕ → ℝ) (L : ℕ)

def value (ok : Bool) (i : ℕ) : ℝ :=
  if ok then acc A i * B L
  else acc A (L+1) * B L + (acc B L - acc B i) * A L

def pot (θ : Bool) (x : ℕ) := value A B L (decide (read x = θ)) (rung L x)

lemma pcode (θ b : Bool) {i : ℕ} (hi : i ≤ L) :
    pot A B L θ (code b i) = value A B L (decide (b=θ)) i := by
  unfold pot
  rw [decode,index b hi]

lemma same (m i : ℕ) (θ b : Bool) (hi : i ≤ L) :
    pot A B L θ (stepC L m b b i) =
    value A B L (decide (b=θ)) (down m i) := by
  rw [stepC, if_pos rfl, pcode _ _ _ _ _ (by unfold down; split <;> omega)]

lemma other (m i : ℕ) (θ b : Bool) (hi : i ≤ L) :
    pot A B L θ (stepC L m (!b) b i) =
    value A B L (decide (b=θ)) (i+1) := by
  rw [stepC, if_neg (by cases b <;> decide)]
  by_cases h : i=L
  · subst i
    rw [if_pos rfl,pcode _ _ _ _ _ le_rfl]
    cases θ <;> cases b <;> simp [value,acc_next] <;> ring
  · rw [if_neg h,pcode _ _ _ _ _ (by omega)]

variable {p : ℝ} {m : ℕ}

lemma point {a : ℝ} (ha : 0 ≤ a) (hA : 0 < A L) (hB : 0 ≤ B L)
    (ca : ∀ i, (1-p)*A i - p*back m A i ≤ a)
    (cb : ∀ i, p ≤ p*B i - (1-p)*back m B i)
    (θ b : Bool) (i : ℕ) (hi : i ≤ L) :
    (if b=θ then (0:ℝ) else 1) * (p*A L) +
    (p * pot A B L θ (stepC L m θ b i) +
    (1-p) * pot A B L θ (stepC L m (!θ) b i)) -
    value A B L (decide (b=θ)) i ≤ a * B L := by
  by_cases h : b=θ
  · subst b
    rw [same _ _ _ _ _ _ _ hi,other _ _ _ _ _ _ _ hi]
    simp only [if_true,decide_true,value,acc_next,acc_back]
    linarith [mul_le_mul_of_nonneg_right (ca i) hB]
  · have e : θ = !b := by cases θ <;> cases b <;> simp_all
    have e' : (!θ) = b := by simp [e]
    have aux : pot A B L θ (stepC L m θ b i) = value A B L (decide (b=θ)) (i+1) := by
      rw [show stepC L m θ b i = stepC L m (!b) b i by rw [e]]
      exact other A B L m i θ b hi
    rw [aux,e',same _ _ _ _ _ _ _ hi]
    simp only [h,if_false,decide_false,value,acc_next,acc_back,Bool.false_eq_true]
    linarith [mul_le_mul_of_nonneg_right (cb i) hA.le, mul_nonneg ha hB]

theorem attain {N : ℕ} (h : 2*(L+1) ≤ N) (hp : 1/2 < p) (hp1 : p < 1)
    {a : ℝ} (ha : 0 ≤ a) (hA : 0 < A L) (hB : 0 ≤ B L)
    (ca : ∀ i, (1-p)*A i - p*back m A i ≤ a)
    (cb : ∀ i, p ≤ p*B i - (1-p)*back m B i) :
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

end SharpT.Grade
