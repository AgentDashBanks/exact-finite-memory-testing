import SharpT.Toggle
import SharpT.Reciprocal

noncomputable section
namespace SharpT.Reciprocal
open Finset Real
abbrev Weight := Finset ℕ → ℝ
def wt (z : ℝ) (U : Finset ℕ) (f : Lab) : Weight :=
  fun b => ∏ i ∈ U, if decide (i ∈ b) = f i then z else 1
def mass (w : Weight) (F : Fam) := ∑ b ∈ F, w b
variable {z a c h : ℝ} {U : Finset ℕ} {F G : Fam} {i : ℕ} {f : Lab} {w : Weight}

lemma wt_pos (hz : 0 < z) (b : Finset ℕ) : 0 < wt z U f b := by
  apply prod_pos
  intro j _
  split <;> positivity

lemma m_nonneg (hz : 0 < z) : 0 ≤ mass (wt z U f) F :=
  sum_nonneg fun b _ => (wt_pos hz b).le

lemma m_mono (hz : 0 < z) (sub : G ⊆ F) : mass (wt z U f) G ≤ mass (wt z U f) F :=
  sum_le_sum_of_subset_of_nonneg sub fun b _ _ => (wt_pos hz b).le

lemma m_split (w : Weight) (F : Fam) (i : ℕ) (e : Bool) :
    mass w (ev F i e) + mass w (ev F i (!e)) = mass w F := by
  cases e
  · rw [add_comm]
    exact sum_filter_add_sum_filter_not _ _ _
  · exact sum_filter_add_sum_filter_not _ _ _

lemma weight_adj (hz : 0 < z) (hz' : z ≤ 1) {b d : Finset ℕ} (ad : Adj i b d) :
    z * wt z U f b ≤ wt z U f d := by
  have eq : ∀ V : Finset ℕ, i ∉ V → wt z V f b = wt z V f d := by
    intro V hi
    apply prod_congr rfl
    intro j hj
    simp [ad j (by rintro rfl; contradiction)]
  by_cases hi : i ∈ U
  · have e := eq (U.erase i) (by simp)
    have p : 0 < wt z (U.erase i) f d := wt_pos hz d
    unfold wt at *
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase U (fun j => if decide (j ∈ d) = f j then z else 1) hi,e,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ p.le
    split <;> split <;> nlinarith
  rw [eq U hi]
  exact mul_le_of_le_one_left (wt_pos hz d).le hz'

lemma moved (hz : 0 < z) (hz' : z ≤ 1) (m : Move F i (f i)) :
    mass (wt z U f) F ≤ (1+1/z)*mass (wt z U f) (ev F i (f i)) := by
  classical
  let A := ev F i (!f i)
  let B := ev F i (f i)
  let W := wt z U f
  have ex : ∀ b, ∃ d, b ∈ A → d ∈ B ∧ Adj i b d := by
    intro b
    by_cases hb : b ∈ A
    · obtain ⟨d,h,e⟩ := m b (ev_subset _ _ _ hb)
      exact ⟨d,fun _ => ⟨h,e⟩⟩
    exact ⟨b,fun h => (hb h).elim⟩
  choose g hg using ex
  have inj : Set.InjOn g A := by
    intro b hb d hd e
    ext l
    by_cases li : l = i
    · subst l
      exact (mem_ev.mp hb).2.trans (mem_ev.mp hd).2.symm
    rw [(hg b hb).2 l li,(hg d hd).2 l li,e]
  have aux : z * mass W A ≤ mass W B := by
    unfold mass
    rw [mul_sum]
    calc
      _ ≤ ∑ b ∈ A, W (g b) := sum_le_sum fun b hb => weight_adj hz hz' (hg b hb).2
      _ = mass W (A.image g) := (sum_image inj).symm
      _ ≤ mass W B := m_mono hz (by
        intro d hd
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
        exact (hg b hb).1)
  change mass W F ≤ (1+1/z)*mass W B
  have sp : mass W B + mass W A = mass W F := m_split _ _ _ _
  rw [← sp,add_mul,one_mul,one_div,inv_mul_eq_div]
  gcongr
  rwa [le_div_iff₀ hz,mul_comm]

lemma moved_frac (hz : 0 < z) (hz' : z ≤ 1) (m : Move F i (f i)) :
    z/(1+z)*mass (wt z U f) F ≤ mass (wt z U f) (ev F i (f i)) := by
  have t := mul_le_mul_of_nonneg_left (moved (U := U) hz hz' m)
    (show 0 ≤ z/(1+z) by positivity)
  rwa [← mul_assoc,show z/(1+z)*(1+1/z) = 1 by field_simp; ring,one_mul] at t

lemma m_triple (w : Weight) (F : Fam) (i j : ℕ) (e g : Bool)
    (d : Disjoint (ev F i e) (ev F j g)) :
    mass w (ev F i e) + mass w (ev F j g) + mass w (ev (ev F i (!e)) j (!g)) = mass w F := by
  have eq : ev (ev F i (!e)) j g = ev F j g := by
    ext b
    simp only [mem_ev]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    have n : ¬ (i ∈ b ↔ e = true) :=
      fun t => disjoint_left.mp d (mem_ev.mpr ⟨h.1,t⟩) (mem_ev.mpr h)
    cases e <;> simp_all
  have s := m_split w (ev F i (!e)) j g
  rw [eq] at s
  rw [add_assoc,s,m_split]


def Covered (U : Finset ℕ) (F : Fam) (f : Lab) : Prop :=
  ∀ i, i ∉ U → ∀ b ∈ F, ¬ (i ∈ b ↔ f i = true)

lemma select_move (q : Ref z a c h) (sl : z*c < z/(1+z)+(z/(1+z))^2)
    (hf : LadFam F) (many : 2 ≤ F.card) (cov : Covered U F f)
    (P : 0 < mass (wt z U f) F) :
    (∃ i ∈ U, z*c^2 * mass (wt z U f) F ≤ mass (wt z U f) (ev F i (f i))) ∨
    (∃ i ∈ U, ∃ j ∈ U, Disjoint (ev F i (f i)) (ev F j (f j)) ∧
      mass (wt z U f) (ev F i (f i)) ≤ z*c^2 * mass (wt z U f) F ∧
      mass (wt z U f) F ≤ (1+1/z)*mass (wt z U f) (ev F i (f i)) +
        mass (wt z U f) (ev F j (f j))) := by
  let W := wt z U f
  have hz := q.zpos
  have hc := q.cpos
  have he := q.orig
  have outside : ∀ i, i ∉ U → mass W (ev F i (f i)) = 0 := by
    intro i hi
    have e : ev F i (f i) = ∅ := by
      ext b
      rw [mem_ev, show (b ∈ (∅ : Fam)) = False by simp,iff_false]
      exact fun hb => cov i hi b hb.1 hb.2
    simp [mass,e]
  by_cases big : ∃ i, z*c^2 * mass W F ≤ mass W (ev F i (f i))
  · obtain ⟨i,s⟩ := big
    refine Or.inl ⟨i,?_,s⟩
    by_contra h
    rw [outside i h] at s
    exact (not_lt.mpr s) (mul_pos (by positivity) P)
  push_neg at big
  have fact : (1+1/z)*(z*c^2) < 1 := by
    rw [show (1+1/z)*(z*c^2) = z*c^2+c^2 by field_simp; ring]
    have : c < 1 := by linarith [show 0 < z*c^2 by positivity]
    nlinarith
  have small (i : ℕ) : (1+1/z)*mass W (ev F i (f i)) < mass W F := by
    apply lt_trans (mul_lt_mul_of_pos_left (big i) (show 0 < 1+1/z by positivity))
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left P fact
  rcases moves_ladFam hf many f with ⟨i,m⟩ | ⟨i,j,d,m⟩ | ⟨i,j,k,m,n,p⟩
  · exact ((not_le.mpr (small i)) (moved hz q.zle m)).elim
  · have t : mass W F ≤ (1+1/z)*mass W (ev F i (f i)) + mass W (ev F j (f j)) := by
      have v := (moved (U := U) hz q.zle m).trans (mul_le_mul_of_nonneg_left
        (m_mono hz (show ev (ev F j (!f j)) i (f i) ⊆ ev F i (f i) from
          fun b hb => mem_ev.mpr ⟨ev_subset _ _ _ (mem_ev.mp hb).1,(mem_ev.mp hb).2⟩)) (by positivity))
      linarith only [v,m_split W F j (f j)]
    refine Or.inr ⟨i,?_,j,?_,d,(big i).le,t⟩
    · by_contra u
      rw [outside i u, mul_zero,zero_add] at t
      linarith [big j,mul_pos hc P,congrArg (· * mass W F) he]
    · by_contra u
      rw [outside j u,add_zero] at t
      exact (not_le.mpr (small i)) t
  · let r := z/(1+z)
    have hr : 0 < r := by unfold r; positivity
    have lower (l : ℕ) : c * mass W F < mass W (ev F l (!f l)) := by
      linarith only [m_split W F l (f l),big l,congrArg (· * mass W F) he]
    have x := (mul_lt_mul_of_pos_left (lower j) hr).trans_le (moved_frac hz q.zle m)
    have y := (mul_lt_mul_of_pos_left (lower k) hr).trans_le (moved_frac hz q.zle n)
    have u := (mul_lt_mul_of_pos_left y hr).trans_le (moved_frac hz q.zle p)
    have v : mass W (ev (ev (ev F k (!f k)) i (f i)) j (f j)) ≤
        mass W (ev (ev F i (f i)) j (f j)) := by
      rw [ev_comm F k i]
      apply m_mono hz
      intro b hb
      exact mem_ev.mpr ⟨ev_subset _ _ _ (mem_ev.mp hb).1,(mem_ev.mp hb).2⟩
    rw [ev_comm F j i] at x
    have sl' : z*c < r+r^2 := sl
    have g := mul_lt_mul_of_pos_right sl' (mul_pos hc P)
    exfalso
    change z*c*(c*mass W F) < (r+r^2)*(c*mass W F) at g
    linarith only [g,x,u.trans_le v,m_split W (ev F i (f i)) j (f j),big i]

end SharpT.Reciprocal
