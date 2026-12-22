import SharpT.Exact
noncomputable section
namespace SharpT.Graph
open Finset Real
def edge (G : Graph) (a b : ℝ) (y t : ℕ) :=
  ∑ c : Bool, if G.lbl c y = t then pc a b c else 0
def flux (G : Graph) (a b : ℝ) (μ : ℕ → ℝ) (R : Finset ℕ) (t : ℕ) :=
  ∑ y ∈ G.V \ R, μ y * G.edge a b y t
def sendTo (R : Finset ℕ) (m u : ℕ) := if u ∈ R then u else m
def reset (G : Graph) (R : Finset ℕ) (m i : ℕ) : Graph where
  V := insert m R
  a y := sendTo R m (if y=m then i else G.a y)
  b y := sendTo R m (if y=m then i else G.b y)
  ha := by intros; unfold sendTo; split_ifs <;> simp_all
  hb := by intros; unfold sendTo; split_ifs <;> simp_all

variable {G : Graph} {R : Finset ℕ} {a b : ℝ} {μ : ℕ → ℝ} {m i t : ℕ}
lemma stat_edge (st : G.Stat a b μ) (ht : t ∈ G.V) :
    ∑ y ∈ G.V, μ y*G.edge a b y t = μ t := by
  simp only [edge,mul_sum,mul_ite,mul_zero]
  exact st _ ht

lemma reset_conn (irr : G.Irred) (sub : R ⊆ G.V) (hm : m ∈ G.V) (out : m ∉ R)
    (i : ℕ) (ht : t ∈ insert m R) : (G.reset R m i).Conn t m := by
  classical
  let H := G.reset R m i
  let L := R.filter (fun y => ¬ H.Conn y m)
  by_contra bad
  have tr : t ∈ R := (mem_insert.mp ht).resolve_left (by
    intro e; subst t; exact bad (conn_refl _))
  have tl : t ∈ L := mem_filter.mpr ⟨tr,bad⟩
  obtain ⟨y,hy,c,hc⟩ := exit_edge (irr.2 t (sub tr) m hm) tl
    (fun h => out (mem_filter.mp h).1)
  obtain ⟨yr,yb⟩ := mem_filter.mp hy
  have ne : y ≠ m := by rintro rfl; contradiction
  have l : H.lbl c y = sendTo R m (G.lbl c y) := by cases c <;> simp [H,lbl,reset,ne]
  apply yb
  apply conn_trans (conn_lbl (conn_refl y) c)
  rw [l,sendTo]
  split
  · rename_i hr
    exact of_not_not fun h => hc (mem_filter.mpr ⟨hr,h⟩)
  · exact conn_refl _

def visits (G : Graph) (R : Finset ℕ) (m : ℕ) (a b : ℝ) (i t : ℕ) :=
  (G.reset R m i).tw a b t / (G.reset R m i).tw a b m

lemma visits_nn (ha : 0 < a) (hb : 0 < b) : 0 ≤ G.visits R m a b i t := by
  have nn (H : Graph) (r : ℕ) : 0 ≤ H.tw a b r :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> positivity
  exact div_nonneg (nn _ _) (nn _ _)

set_option maxHeartbeats 900000 in
lemma visits_eq (irr : G.Irred) (sub : R ⊆ G.V) (hm : m ∈ G.V) (out : m ∉ R)
    (ha : 0 < a) (hb : 0 < b) (ab : a+b=1) (hi : i ∈ R) (ht : t ∈ R) :
    (if i=t then (1:ℝ) else 0) + ∑ y ∈ R, G.visits R m a b i y * G.edge a b y t =
      G.visits R m a b i t := by
  let H := G.reset R m i
  have pm : 0 < H.tw a b m :=
    tw_pos ha hb (tree_exists (show m ∈ H.V from mem_insert_self _ _) (fun y hy => reset_conn irr sub hm out i hy))
  have st : H.Stat a b (H.tw a b) := fun _ h => mctt ab h
  have s := stat_edge st (show t ∈ H.V from mem_insert_of_mem ht)
  have nt : m ≠ t := by rintro rfl; contradiction
  have e : H.edge a b m t = if i=t then 1 else 0 := by
    by_cases h : i=t <;> simp [edge,H,reset,lbl,sendTo,hi,pc,h,ht,add_comm b a,ab]
  have k (y : ℕ) (hy : y ∈ R) : H.edge a b y t = G.edge a b y t := by
    have ne : y ≠ m := by rintro rfl; contradiction
    unfold edge
    apply sum_congr rfl
    intro c _
    have l : H.lbl c y = sendTo R m (G.lbl c y) := by cases c <;> simp [H,lbl,reset,ne]
    rw [l,sendTo]
    split
    · rfl
    · rename_i o
      have n : G.lbl c y ≠ t := by rintro u; rw [u] at o; contradiction
      simp [nt,n]
  change ∑ y ∈ insert m R, H.tw a b y * H.edge a b y t = H.tw a b t at s
  rw [sum_insert out,e] at s
  unfold visits
  change _ + (∑ y ∈ R, H.tw a b y / H.tw a b m * G.edge a b y t) = H.tw a b t / H.tw a b m
  rw [← s,add_div,mul_div_cancel_left₀ _ pm.ne',div_eq_mul_inv (∑ x ∈ R, H.tw a b x * H.edge a b x t), sum_mul]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [k y hy,div_eq_mul_inv]; ring
end SharpT.Graph
