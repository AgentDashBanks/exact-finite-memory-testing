import SharpT.MoveMass
noncomputable section
namespace SharpT.Reciprocal
open Finset Real
variable {z a c h : ℝ} {U : Finset ℕ} {F G : Fam} {i : ℕ} {f : Lab}

lemma pin_cov {e : Bool} (cov : Covered U F f) (sub : G ⊆ ev F i e) :
    Covered (U.erase i) G (Function.update f i (!e)) := by
  intro j hj b hb
  by_cases ji : j = i
  · subst j
    have ht := (mem_ev.mp (sub hb)).2
    cases e <;> simp_all
  rw [Function.update_of_ne ji]
  exact cov j (by simpa [ji] using hj) b (ev_subset _ _ _ (sub hb))

lemma pin_w {e : Bool} (hi : i ∈ U) (sub : G ⊆ ev F i e) (z : ℝ) :
    mass (wt z U f) G =
    (if e = f i then z else 1) * mass (wt z (U.erase i) (Function.update f i (!e))) G := by
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have be : decide (i ∈ b) = e := by
    have := (mem_ev.mp (sub hb)).2
    cases e <;> simp_all
  unfold wt
  rw [← mul_prod_erase _ _ hi,be]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma singleton_bound (q : Ref z a c h) (few : F.card ≤ 1) :
    (mass (wt z U f) F)^a ≤ mass (wt z⁻¹ U f) F := by
  have hz := q.zpos
  rcases F.eq_empty_or_nonempty with eq|ne
  · subst F
    simp [mass,Real.zero_rpow (show a ≠ 0 by linarith [q.az])]
  obtain ⟨b,hb⟩ := card_eq_one.mp (le_antisymm few (card_pos.mpr ne))
  subst F
  simp only [mass,sum_singleton]
  have p : wt z U f b ≤ 1 := by
    apply prod_le_one
    · intro j _
      split <;> positivity
    intro j _
    split <;> first | exact q.zle | exact le_rfl
  have t : 1 ≤ wt z⁻¹ U f b := by
    rw [← show (∏ _i ∈ U, (1:ℝ)) = 1 by simp]
    apply prod_le_prod (fun _ _ => zero_le_one)
    intro j _
    split
    · exact (one_le_inv₀ hz).mpr q.zle
    exact le_rfl
  exact (Real.rpow_le_one (wt_pos hz b).le p (zero_le_one.trans q.az)).trans t

theorem compare_fam (q : Ref z a c h) (sl : z*c < z/(1+z)+(z/(1+z))^2)
    (hf : LadFam F) (cov : Covered U F f) :
    (mass (wt z U f) F)^a ≤ mass (wt z⁻¹ U f) F := by
  induction U using Finset.strongInductionOn generalizing F f with
  | _ U ih =>
  by_cases few : F.card ≤ 1
  · exact singleton_bound q few
  have many : 2 ≤ F.card := by omega
  have hz := q.zpos
  let W := wt z U f
  let V := wt z⁻¹ U f
  let P := mass W F
  have pos : 0 < P := sum_pos (fun b _ => wt_pos hz b) (card_pos.mp (by omega))
  have gain {i : ℕ} (hi : i ∈ U) :
      bad z a (mass W (ev F i (f i))/P) * P^a ≤ mass V (ev F i (f i)) := by
    let G := ev F i (f i)
    let g := Function.update f i (!f i)
    have aux := ih _ (erase_ssubset hi) (ladFam_ev hf i (f i)) (pin_cov cov (Subset.rfl : G ⊆ G))
    have m : 0 ≤ mass (wt z (U.erase i) g) G := m_nonneg hz
    unfold bad W V
    rw [pin_w (f := f) hi (Subset.rfl : G ⊆ G),pin_w (f := f) hi (Subset.rfl : G ⊆ G) z⁻¹,
        if_pos rfl,if_pos rfl]
    change (z * mass (wt z (U.erase i) g) G / P / z)^a / z * P^a ≤ _
    rw [show ∀ x : ℝ, z*x/P/z=x/P by intro x; field_simp; ring,
      Real.div_rpow m pos.le,div_right_comm,div_mul_cancel₀ _ (Real.rpow_pos_of_pos pos a).ne',
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right aux hz.le
  have rest {i : ℕ} (hi : i ∈ U) {G : Fam} (hg : LadFam G) (sub : G ⊆ ev F i (!f i)) :
      (mass W G/P)^a * P^a ≤ mass V G := by
    have aux := ih _ (erase_ssubset hi) hg (pin_cov cov sub)
    rw [Real.div_rpow (show 0 ≤ mass W G from m_nonneg hz) pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos pos a).ne']
    unfold W V
    rw [pin_w (f := f) hi sub z,pin_w (f := f) hi sub z⁻¹,
        if_neg (by cases f i <;> decide : (!f i) ≠ f i),if_neg (by cases f i <;> decide : (!f i) ≠ f i),one_mul,one_mul]
    exact aux
  have pa := Real.rpow_pos_of_pos pos a
  rcases select_move q sl hf many cov pos with ⟨i,hi,lo⟩|⟨i,hi,j,hj,d,lo,t⟩
  · have u := binary (x := mass W (ev F i (f i))/P) q ((le_div_iff₀ pos).mpr lo)
      ((div_le_one pos).mpr (m_mono hz (ev_subset _ _ _)))
    have e : 1 - mass W (ev F i (f i))/P = mass W (ev F i (!f i))/P := by
      field_simp
      unfold P
      linarith [m_split W F i (f i)]
    rw [e] at u
    have v := mul_le_mul_of_nonneg_right u pa.le
    rw [one_mul,add_mul] at v
    change P^a ≤ mass V F
    rw [← m_split V F i (f i)]
    exact v.trans (add_le_add (gain hi) (rest hi (ladFam_ev hf i _) Subset.rfl))
  · let A := ev F i (f i)
    let B := ev F j (f j)
    let D := ev (ev F i (!f i)) j (!f j)
    have mn : 0 ≤ mass W D := m_nonneg hz
    have sp : mass W A + mass W B + mass W D = P := m_triple W F i j _ _ d
    have sum : mass W A/P + mass W B/P ≤ 1 := by
      rw [← add_div,div_le_one pos]
      linarith
    have lower : 1-(1+1/z)*(mass W A/P) ≤ mass W B/P := by
      rw [← mul_div_assoc,sub_le_iff_le_add,← add_div,le_div_iff₀ pos,one_mul,add_comm]
      exact t
    have u := pair q (div_nonneg (m_nonneg hz) pos.le) (div_nonneg (m_nonneg hz) pos.le)
      sum ((div_le_iff₀ pos).mpr lo) lower
    have e : 1 - mass W A/P - mass W B/P = mass W D/P := by field_simp; linarith
    rw [e] at u
    have v := mul_le_mul_of_nonneg_right u pa.le
    rw [one_mul,add_mul,add_mul] at v
    change P^a ≤ mass V F
    rw [← m_triple V F i j _ _ d]
    exact v.trans (add_le_add (add_le_add (gain hi) (gain hj))
      (rest hi (ladFam_ev (ladFam_ev hf i _) j _) (ev_subset _ _ _)))


theorem ladder {s : ℕ → ℕ} {L : ℕ} (hs : Lad s) (f : Lab) (hz : 0 < z) (hz' : z < 1) :
    (∑ b ∈ paths s 0 L, z ^ (Bset f L b).card) ^ (alpha z) ≤
      ∑ b ∈ paths s 0 L, z⁻¹ ^ (Bset f L b).card := by
  let U := Ioo 0 L
  let g : Lab := fun i => if i ∈ U then f i else decide (L < i)
  have cov : Covered U (paths s 0 L) g := by
    intro i hi b hb
    have h := mem_paths.mp hb
    simp only [g,if_neg hi,decide_eq_true_eq]
    intro t
    have n : ¬ (0 < i ∧ i < L) := by simpa [U] using hi
    by_cases e : L < i
    · exact (not_le.mpr e) (h.mem_Icc (t.mpr e)).2
    have m : i ∈ b := by
      rcases (show i = 0 ∨ i = L by omega) with rfl|rfl
      · exact h.2.1
      · exact h.2.2.1
    exact e (t.mp m)
  have hf : LadFam (paths s 0 L) := by
    refine ⟨s,L,id,hs,strictMono_id,?_⟩
    rw [show (image (id : ℕ → ℕ)) = id from funext fun b => image_id,image_id]
  have eq (x : ℝ) : mass (wt x U g) (paths s 0 L) =
      ∑ b ∈ paths s 0 L, x ^ (Bset f L b).card := by
    apply sum_congr rfl
    intro b _
    unfold wt
    rw [← prod_filter,prod_const]
    have e : U.filter (fun i => decide (i ∈ b) = g i) = Bset f L b :=
      filter_congr fun i hi => by simp [g,hi]
    rw [e]
  rw [← eq,← eq]
  exact compare_fam (reference hz hz') (slope_test hz hz'.le) hf cov
end SharpT.Reciprocal
