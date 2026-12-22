import SharpT.Ergodic

noncomputable section
namespace SharpT.Full
set_option maxHeartbeats 1800000
open Graph Finset Real Filter Topology
variable {G : Graph} {p : ℝ} {N : ℕ}

lemma flip_dist (G : Graph) (p : ℝ) (θ : Bool) (s t x : ℕ) :
    G.dist (1-p) θ s t x = G.dist p (!θ) s t x := by
  have e : Pin (1-p) θ = Pin p (!θ) := by cases θ <;> simp [Pin]
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [Graph.dist, ih, e]

lemma flip_lim (G : Graph) (p : ℝ) (g : ℕ → Bool) (θ : Bool) (s : ℕ) :
    G.errLim (1-p) g θ s = G.errLim p (fun x => !(g x)) (!θ) s := by
  have h (x : ℕ) : (!(g x)) = (!θ) ↔ g x = θ := by cases g x <;> cases θ <;> decide
  simp only [errLim, errT, wrong, flip_dist, h]

lemma flip_ED (G : Graph) (p : ℝ) (g : ℕ → Bool) :
    G.ED (1-p) g = G.ED p (fun x => !(g x)) := by
  unfold ED
  congr 1
  ext z
  constructor
  · rintro ⟨θ,s,hs,rfl⟩
    exact ⟨!θ,s,hs,flip_lim G p g θ s⟩
  · rintro ⟨θ,s,hs,rfl⟩
    refine ⟨!θ,s,hs,?_⟩
    rw [flip_lim, Bool.not_not]

theorem reflect_OPT (p : ℝ) (N : ℕ) : OPT (1-p) N = OPT p N := by
  unfold OPT
  congr 1
  ext z
  constructor
  · rintro ⟨G,h,g,rfl⟩
    exact ⟨G,h,(fun x => !(g x)),flip_ED G p g⟩
  · rintro ⟨G,h,g,rfl⟩
    refine ⟨G,h,fun x => !(g x),?_⟩
    have e := flip_ED G p (fun x => !(g x))
    simp only [Bool.not_not] at e
    exact e.symm

lemma mass {s : ℕ} (hs : s ∈ G.V) (p : ℝ) (θ : Bool) (t : ℕ) :
    ∑ x ∈ G.V, G.dist p θ s t x = 1 := by
  induction t with
  | zero => simp only [Graph.dist]; rw [sum_ite_eq' G.V s (fun _ => (1:ℝ)), if_pos hs]
  | succ t ih =>
    simp only [Graph.dist]
    rw [sum_comm, ← ih]
    apply sum_congr rfl
    intro y hy
    rw [sum_comm]
    have h (c : Bool) : ∑ x ∈ G.V, (if G.lbl c y = x then G.dist p θ s t y * Pin p θ c else 0) =
        G.dist p θ s t y * Pin p θ c := by rw [sum_ite_eq, if_pos (lbl_mem hy)]
    rw [sum_congr rfl (fun c _ => h c), ← mul_sum, Pin_sum, mul_one]

lemma fair_lower (hne : G.V.Nonempty) (g : ℕ → Bool) : 1/2 ≤ G.ED (1/2) g := by
  obtain ⟨s,hs⟩ := hne
  by_contra! h
  have bound (θ : Bool) : ∀ᶠ t in atTop, G.errT (1/2) g θ s t < 1/2 := by
    have hx : G.errLim (1/2) g θ s ≤ G.ED (1/2) g :=
      le_csSup (ED_bdd _ _) ⟨θ,s,hs,rfl⟩
    exact eventually_lt_of_limsup_lt (hx.trans_lt h)
      (isBoundedUnder_of ⟨1, fun T => (errT_bounds (by norm_num) (by norm_num) hs g T).2⟩)
  obtain ⟨T,⟨a,b⟩,c⟩ := (((bound true).and (bound false)).and (eventually_gt_atTop 0)).exists
  have pair (t : ℕ) : G.wrong (1/2) g true s t + G.wrong (1/2) g false s t = 1 := by
    unfold wrong
    rw [← sum_add_distrib]
    apply Eq.trans _ (mass hs (1/2) true t)
    apply sum_congr rfl
    intro x _
    have d := flip_dist G (1/2) false s t x
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at d
    rw [d]
    cases g x <;> simp
  have e : G.errT (1/2) g true s T + G.errT (1/2) g false s T = 1 := by
    unfold errT
    rw [← add_div, ← sum_add_distrib]
    simp only [pair]
    simp [div_self (show (T:ℝ) ≠ 0 by positivity)]
  linarith

lemma perfect_lower (hne : G.V.Nonempty) (g : ℕ → Bool) : 0 ≤ G.ED 1 g := by
  obtain ⟨s,hs⟩ := hne
  apply le_trans _ (show G.errLim 1 g true s ≤ G.ED 1 g from
    le_csSup (ED_bdd _ _) ⟨true,s,hs,rfl⟩)
  have dn (t x : ℕ) : 0 ≤ G.dist 1 true s t x := by
    induction t generalizing x with
    | zero => simp [Graph.dist]; split <;> norm_num
    | succ t ih =>
      rw [Graph.dist]
      refine sum_nonneg fun y _ => sum_nonneg fun c _ => ?_
      split
      · exact mul_nonneg (ih y) (by cases c <;> norm_num [Pin,pc])
      · exact le_rfl
  have w (t : ℕ) : G.wrong 1 g true s t ≤ 1 := by
    apply le_trans _ (mass hs 1 true t).le
    unfold wrong
    exact sum_le_sum fun x _ => by split <;> first | exact dn _ _ | exact le_rfl
  have u (t : ℕ) : G.errT 1 g true s t ≤ 1 := by
    by_cases ht : t = 0
    · simp [ht,errT]
    apply (div_le_iff₀ (show (0:ℝ) < t by positivity)).mpr
    exact (sum_le_sum (s := range t) (fun i _ => w (i+1))).trans (by simp)
  apply le_limsup_of_le (isBoundedUnder_of ⟨1,u⟩)
  intro b hb
  obtain ⟨t,ht⟩ := hb.exists
  apply le_trans _ ht
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun x _ => by
    split <;> first | exact le_rfl | exact dn _ _) (by positivity)

def reader (h : 2 ≤ N) : Graph where
  V := range N
  a := fun _ => 1
  b := fun _ => 0
  ha := fun _ _ => mem_range.mpr (by omega)
  hb := fun _ _ => mem_range.mpr (by omega)

def readBit (x : ℕ) := decide (x = 1)

lemma read_err (h : 2 ≤ N) (p : ℝ) (θ : Bool) {s : ℕ} (hs : s ∈ (reader h).V) :
    (reader h).errLim p readBit θ s = 1-p := by
  have w (t : ℕ) : (reader h).wrong p readBit θ s (t+1) = 1-p := by
    have d (x : ℕ) : (reader h).dist p θ s (t+1) x =
        (if 0 = x then Pin p θ true else 0) + (if 1 = x then Pin p θ false else 0) := by
      rw [Graph.dist]
      simp only [Fintype.sum_bool, lbl, if_true, Bool.false_eq_true, if_false,
        show (reader h).a = fun _ => 1 from rfl, show (reader h).b = fun _ => 0 from rfl,
        sum_add_distrib]
      by_cases z : 0 = x <;> by_cases o : 1 = x <;>
        simp only [z, o, if_true, if_false, sum_const_zero, ← sum_mul, mass hs, one_mul]
    have z : 0 ∈ (reader h).V := mem_range.mpr (by omega)
    have o : 1 ∈ (reader h).V := mem_range.mpr (by omega)
    cases θ
    · rw [wrong, sum_eq_single_of_mem 1 o]
      · simp [d,readBit,Pin,pc]
      · intro x _ hx
        simp [readBit,hx]
    · rw [wrong, sum_eq_single_of_mem 0 z]
      · simp [d,readBit,Pin,pc]
      · intro x _ hx
        by_cases ho : x = 1
        · simp [ho,readBit]
        · simp [d,Ne.symm hx,Ne.symm ho]
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with T ht
  simp only [errT,w,sum_const,card_range,nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (show (T:ℝ) ≠ 0 by positivity)).symm

lemma reader_opt (h : 2 ≤ N) (p : ℝ)
    (lo : ∀ G : Graph, G.V.Nonempty → ∀ g, 1-p ≤ G.ED p g) : OPT p N = 1-p := by
  have card : (reader h).V.card = N := card_range _
  have ne : (reader h).V.Nonempty := card_pos.mp (card.symm ▸ (by omega : 0 < N))
  have e : (reader h).ED p readBit = 1-p := by
    apply le_antisymm _ (lo _ ne _)
    refine csSup_le ?_ ?_
    · obtain ⟨s,hs⟩ := ne
      exact ⟨_,true,s,hs,rfl⟩
    · rintro _ ⟨θ,s,hs,rfl⟩
      exact (read_err h p θ hs).le
  unfold OPT
  have b : ∀ z ∈ {z | ∃ G : Graph, G.V.card = N ∧ ∃ g : ℕ → Bool, z = G.ED p g}, 1-p ≤ z := by
    rintro _ ⟨G,hc,g,rfl⟩
    exact lo _ (card_pos.mp (by omega)) _
  have a : 1-p ∈ {z | ∃ G : Graph, G.V.card = N ∧ ∃ g : ℕ → Bool, z = G.ED p g} :=
    ⟨_,card,_,e.symm⟩
  exact le_antisymm (csInf_le ⟨_,b⟩ a) (le_csInf ⟨_,a⟩ b)

theorem fair (h : 2 ≤ N) : OPT (1/2) N = 1/2 := by
  have e : (1:ℝ)-1/2 = 1/2 := by norm_num
  exact (reader_opt h (1/2) (fun _ hn g => by rw [e]; exact fair_lower hn g)).trans e

theorem perfect (h : 2 ≤ N) : OPT 1 N = 0 := by
  simpa using reader_opt h 1 (fun _ hn g => by simpa using perfect_lower hn g)

theorem inverted (h : 2 ≤ N) : OPT 0 N = 0 := by
  simpa using (reflect_OPT 1 N).trans (perfect h)

theorem center_limit : Tendsto (fun N : ℕ => -log (OPT (1/2) N) / N) atTop (𝓝 0) := by
  apply (tendsto_const_nhds (x := -log (1/2)) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_ge_atTop 2] with N h
  rw [fair h]

end SharpT.Full
