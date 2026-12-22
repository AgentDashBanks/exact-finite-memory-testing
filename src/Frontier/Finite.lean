import Frontier.Side
noncomputable section
namespace SharpT
open Finset Real Filter Grade Frontier Topology
variable {x b C : ℝ}
namespace Graph
variable {G : Graph}

lemma stationary_strong (law : Law x b C) (irr : G.Irred) {p : ℝ} (hp : 1/2 < p)
    (hp1 : p < 1) (e : x*(1-p)=p) : -log (G.Pe p) ≤ budget x b C G.V.card := by
  classical
  let f := fun t => G.pi0 p t < G.pi1 p t
  by_cases h : 2*(G.V.filter f).card ≤ G.V.card
  · apply side law irr (by linarith) (by linarith) e (filter_subset _ _) h
    · exact fun _ ht => le_of_lt (mem_filter.mp ht).2
    · intro t ht
      exact le_of_not_gt fun v => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,v⟩)
  have ir : G.swap.Irred := ⟨irr.1,fun u hu v hv => conn_swap.mpr (irr.2 u hu v hv)⟩
  have a : G.swap.pi1 p = G.pi0 p := by
    funext t
    unfold pi1 pi0
    simp only [← tw_swap,show G.swap.V=G.V from rfl]
  have d : G.swap.pi0 p = G.pi1 p := by
    funext t
    unfold pi1 pi0
    simp only [← tw_swap,show G.swap.V=G.V from rfl]
  have z : G.Pe p=G.swap.Pe p := by
    unfold Pe
    rw [a,d]
    simp only [show G.swap.V=G.V from rfl,min_comm]
  rw [z]
  let S := G.V.filter (fun t => ¬ f t)
  have sm : 2*S.card ≤ G.swap.V.card := by
    change 2*S.card ≤ G.V.card
    have : (G.V.filter f).card+S.card=G.V.card := filter_card_add_filter_neg_card_eq_card f
    omega
  apply side law ir (by linarith) (by linarith) e (show S ⊆ G.swap.V from filter_subset _ _) sm
  · rw [a,d]
    exact fun t ht => le_of_not_gt (mem_filter.mp ht).2
  · rw [a,d]
    intro t ht
    apply le_of_lt
    apply of_not_not
    intro hu
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,hu⟩)

lemma budget_mono (law : Law x b C) {N M : ℕ} (hn : 1 ≤ N) (h : N ≤ M) :
    budget x b C N ≤ budget x b C M := by
  have np : (0:ℝ) < N := by exact_mod_cast hn
  have nm : (N:ℝ) ≤ M := by exact_mod_cast h
  unfold budget
  linarith only [log_le_log np nm,mul_le_mul_of_nonneg_right nm (price_nn law)]
theorem ED_strong (hne : G.V.Nonempty) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (law : Law x b C) (e : x*(1-p)=p) (g : ℕ → Bool) :
    exp (-budget x b C G.V.card) ≤ G.ED p g := by
  have hp0 : 0 < p := by linarith
  obtain ⟨U, hU, ha, hb, hirr⟩ := closed_class hne
  obtain ⟨s0, hs0⟩ := hirr.1
  obtain ⟨θ, hθ⟩ := ed_ge_pe hirr hp hp1 g hs0
  have hsb := stationary_strong law hirr hp hp1 e
  have hPe0 := Pe_pos hirr hp0 hp1
  have e1 : exp (-budget x b C U.card) ≤ (G.restrict U ha hb).Pe p := by
    rw [← exp_log hPe0]
    apply exp_le_exp.mpr
    unfold budget
    exact neg_le.mp hsb
  have e2 : budget x b C U.card ≤ budget x b C G.V.card := budget_mono law (card_pos.mpr hirr.1) (card_le_card hU)
  have e3 : (G.restrict U ha hb).errLim p g θ s0 = G.errLim p g θ s0 :=
    (restrict_errLim hp0 hp1 hs0 hU g).symm
  have e4 : G.errLim p g θ s0 ≤ G.ED p g := le_csSup (ED_bdd p g) ⟨θ, s0, hU hs0, rfl⟩
  calc exp (-budget x b C G.V.card) ≤ exp (-budget x b C U.card) := exp_le_exp.mpr (by linarith)
    _ ≤ (G.restrict U ha hb).Pe p := e1
    _ ≤ (G.restrict U ha hb).errLim p g θ s0 := hθ
    _ = G.errLim p g θ s0 := e3
    _ ≤ G.ED p g := e4

end Graph

open Graph in
lemma OPT_strong {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (law : Law x b C) (e : x*(1-p)=p) {N : ℕ} (hN : 1 ≤ N) :
    exp (-budget x b C N) ≤ OPT p N := by
  apply le_csInf
  · refine ⟨_, ⟨range N, fun _ => 0, fun _ => 0, fun _ _ => mem_range.mpr (show 0 < N by omega),
      fun _ _ => mem_range.mpr (show 0 < N by omega)⟩, card_range N, fun _ => true, rfl⟩
  · rintro err ⟨G, hG, g, rfl⟩
    have hne : G.V.Nonempty := card_pos.mp (by omega)
    have := ED_strong hne hp hp1 law e g
    rwa [hG] at this


theorem strong_finite {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (law : Law x b C) (e : x*(1-p)=p) {N : ℕ} (hN : 1 ≤ N) :
    -log (OPT p N) ≤ Graph.budget x b C N := by
  have h := OPT_strong hp hp1 law e hN
  have := log_le_log (exp_pos _) h
  rw [log_exp] at this
  linarith



end SharpT
