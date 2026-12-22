import Frontier.Reset
noncomputable section
namespace SharpT.Graph
open Finset Real
variable {G : Graph} {R : Finset ℕ} {m t : ℕ} {α β : ℝ} {ν μ : ℕ → ℝ}

lemma kill (hirr : G.Irred) (hα : 0 < α) (hβ : 0 < β)
    (hμ : ∀ x ∈ G.V, 0 < μ x) (stμ : G.Stat α β μ)
    (hm : m ∈ G.V) (out : m ∉ R)
    (empty : ∀ y ∈ G.V, y ∉ R → ν y=0)
    (stν : ∀ x ∈ R, ∑ y ∈ G.V, ∑ c : Bool, (if G.lbl c y = x then ν y * pc α β c else 0) = ν x)
    (ht : t ∈ G.V) : ν t ≤ 0 := by
  classical
  obtain ⟨x0, hx0, hmax⟩ := exists_max_image G.V (fun x => ν x / μ x) hirr.1
  set r := ν x0 / μ x0
  have hle : ∀ y ∈ G.V, ν y ≤ r * μ y := fun y hy => by
    have := hmax y hy
    simp only at this
    rwa [div_le_iff₀ (hμ y hy)] at this
  have hpc : ∀ c, 0 < pc α β c := fun c => by cases c <;> simp [pc, hα, hβ]
  set M := G.V.filter (fun y => ν y = r * μ y)
  by_contra bad
  push_neg at bad
  have rpos : 0 < r := pos_of_mul_pos_left (bad.trans_le (hle t ht)) (hμ t ht).le
  have pred : ∀ y ∈ G.V, ∀ c, G.lbl c y ∈ M → y ∈ M := by
    intro y hy c hm
    obtain ⟨hxV, hxe⟩ := mem_filter.mp hm
    have hr : G.lbl c y ∈ R := by
      by_contra h
      have z := empty _ hxV h
      exact (mul_pos rpos (hμ _ hxV)).ne (z.symm.trans hxe)
    have term : ∀ z ∈ G.V, ∀ c' ∈ (univ : Finset Bool),
        (if G.lbl c' z = G.lbl c y then ν z * pc α β c' else 0) ≤
          (if G.lbl c' z = G.lbl c y then r * μ z * pc α β c' else 0) := by
      intro z hz c' _
      split_ifs
      · exact mul_le_mul_of_nonneg_right (hle z hz) (hpc c').le
      · exact le_rfl
    have heq : ∑ z ∈ G.V, ∑ c' : Bool,
        (if G.lbl c' z = G.lbl c y then ν z * pc α β c' else 0) =
        ∑ z ∈ G.V, ∑ c' : Bool,
        (if G.lbl c' z = G.lbl c y then r * μ z * pc α β c' else 0) := by
      rw [stν _ hr, hxe, ← stμ _ hxV, mul_sum]
      apply sum_congr rfl
      intro z _
      rw [mul_sum]
      apply sum_congr rfl
      intro c' _
      split_ifs <;> ring
    have outer := (sum_eq_sum_iff_of_le (fun z hz => sum_le_sum (term z hz))).mp heq y hy
    have inner := (sum_eq_sum_iff_of_le (term y hy)).mp outer c (mem_univ _)
    rw [if_pos rfl, if_pos rfl] at inner
    exact mem_filter.mpr ⟨hy, mul_right_cancel₀ (hpc c).ne' inner⟩
  have hx0M : x0 ∈ M := mem_filter.mpr ⟨hx0, by rw [div_mul_cancel₀ _ (hμ x0 hx0).ne']⟩
  have allM : ∀ y ∈ G.V, ν y = r * μ y := fun y hy =>
    (mem_filter.mp (conn_back pred (hirr.2 y hy x0 hx0) hy hx0M)).2

  exact (mul_pos rpos (hμ _ hm)).ne ((empty _ hm out).symm.trans (allM m hm))

lemma kill_zero (irr : G.Irred) (ha : 0 < α) (hb : 0 < β)
    (hμ : ∀ x ∈ G.V, 0 < μ x) (st : G.Stat α β μ)
    (hm : m ∈ G.V) (out : m ∉ R) (sub : R ⊆ G.V)
    (d : ℕ → ℝ) (sd : ∀ x ∈ R, ∑ y ∈ R, d y*G.edge α β y x=d x)
    (ht : t ∈ R) : d t=0 := by
  have k (w : ℕ → ℝ) (hw : ∀ x ∈ R, ∑ y ∈ R, w y*G.edge α β y x=w x) : w t ≤ 0 := by
    let ν := fun y => if y ∈ R then w y else 0
    have h : ν t ≤ 0 := by
      apply kill irr ha hb hμ st hm out (fun y _ hy => by simp [ν,hy]) _ (sub ht)
      intro x hx
      have e : ∑ y ∈ G.V, ν y*G.edge α β y x=ν x := by
        rw [← sum_subset sub (f:=fun y => ν y*G.edge α β y x)
          (fun y _ hy => by simp [ν,hy])]
        rw [show ν x=w x by simp [ν,hx],← hw x hx]
        exact sum_congr rfl (fun y hy => by simp [ν,hy])
      simpa only [edge,mul_sum,mul_ite,mul_zero] using e
    simpa [ν,ht] using h
  have n := k (fun y => -d y) (by
    intro x hx
    simp only [neg_mul,sum_neg_distrib,sd x hx])
  exact le_antisymm (k d sd) (neg_nonpos.mp n)

theorem resolve (irr : G.Irred) (sub : R ⊆ G.V) (hm : m ∈ G.V) (out : m ∉ R)
    (ha : 0 < α) (hb : 0 < β) (ab : α+β=1)
    (hμ : ∀ x ∈ G.V, 0 < μ x) (st : G.Stat α β μ) (ht : t ∈ R) :
    μ t = ∑ i ∈ R, G.flux α β μ R i * G.visits R m α β i t := by
  let F := G.flux α β μ R
  let U := G.visits R m α β
  let v := fun y => ∑ i ∈ R, F i * U i y
  apply sub_eq_zero.mp
  apply kill_zero irr ha hb hμ st hm out sub (fun y => μ y-v y) _ ht
  intro x hx
  have s := stat_edge st (sub hx)
  rw [← sum_sdiff sub] at s
  change F x + (∑ y ∈ R, μ y*G.edge α β y x)=μ x at s
  have k : F x + (∑ y ∈ R, v y*G.edge α β y x) = v x := by
    unfold v
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    have e : F x = ∑ i ∈ R, F i * (if i=x then 1 else 0) := by simp [hx]
    rw [e,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sum,← mul_add]
    exact congrArg (F i * ·) (visits_eq irr sub hm out ha hb ab hi hx)
  simp only [sub_mul,sum_sub_distrib]
  linarith only [s,k]
end SharpT.Graph
