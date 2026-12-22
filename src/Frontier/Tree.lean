import Frontier.Elim
import Frontier.Mixed
noncomputable section
namespace SharpT.Graph.PowerProof
open Finset Real Frontier
lemma top_pin {x b C : ℝ} (law : Law x b C) {H : Graph} {L : ℕ} (sh : H.LadderShape L) :
    P (ladS H L) (ladLab H L) x⁻¹ (L+1) ≤
      C^(L+1)*(P (ladS H L) (ladLab H L) x (L+1))^b*
      (x^((sites (ladLab H L) (L+1)).erase L).card)^(1-b) := by
  let s := ladS H L
  let l := ladLab H L
  by_cases a : L ∈ sites l (L+1)
  · have hl := (mem_filter.mp a).2
    have lo := sh.pos
    have high : ¬ H.a L < L := by simpa [l,ladLab] using hl
    have tl : H.a L ≤ L := by
      have z := H.ha L (by rw [sh.V,mem_range]; omega)
      rw [sh.V,mem_range] at z; omega
    have top : s (L+1)=1 := by
      simp [s,ladS,ladOth,high,show H.a L=L by omega]
    have e (v : ℝ) : P s l v (L+1) =
        v*P (visitS s L) (Function.update l L false) v (L+1) := by
      rw [← visited lo (Nat.lt_succ_self _) hl]
      unfold P
      rw [filter_true_of_mem]
      intro r hr
      have d := mem_paths.mp hr
      obtain ⟨i,h,lt,le,_⟩ := d.2.2.2 _ d.2.2.1 (by omega)
      rw [top] at le
      rwa [show L=i by omega]
    have es : sites (Function.update l L false) (L+1) = (sites l (L+1)).erase L := by
      ext i
      by_cases u : i=L
      · simp [sites,u]
      · simp [sites,u]
    have xp : 0 < x := by linarith [law.x2]
    have r := mixed law _ (lad_visit (lad_ladS sh) L) (Function.update l L false) (L+1)
    rw [es] at r
    have k := inflate (k:=1) law le_rfl (Pnn (by positivity)) (Pnn xp.le) r
    simp only [pow_one] at k
    change P s l x⁻¹ (L+1) ≤ C^(L+1)*(P s l x (L+1))^b*_
    rw [e,e]
    exact k
  · rw [erase_eq_of_not_mem a]
    exact mixed law _ (lad_ladS sh) _ _

lemma forward_tree {H : Graph} {L : ℕ} (hV : H.V = range (L+1))
    (hfwd : ∀ i < L, H.a i = i+1 ∨ H.b i = i+1) : ((range L).filter (fun i => H.a i ≠ i+1)) ∈ H.trees L := by
  classical
  refine mem_trees.mpr ⟨?_, ?_⟩
  · intro i hi
    rw [mem_filter, mem_range] at hi
    rw [mem_erase, hV, mem_range]
    omega
  · have key : ∀ d i, i + d = L → Reach (H.step L ((range L).filter (fun i => H.a i ≠ i+1))) L i := by
      intro d
      induction d with
      | zero => intro i e; rw [show i = L by omega]; exact Reach.here
      | succ d ih =>
        intro i e
        apply Reach.next
        have hstep : H.step L ((range L).filter (fun i => H.a i ≠ i+1)) i = i+1 := by
          unfold step
          rw [if_neg (by omega)]
          by_cases h : H.a i = i+1
          · rw [if_neg (by simp [h]), h]
          · rw [if_pos (by simp [h]; omega)]
            rcases hfwd i (by omega) with h' | h'
            · exact absurd h' h
            · exact h'
        rw [hstep]
        exact ih (i+1) (by omega)
    intro u hu
    rw [hV, mem_range] at hu
    exact key (L - u) u (by omega)

lemma ladder_case {G : Graph} {t m L : ℕ} {x : ℕ → ℕ} (mw : G.MinWalk t m L x)
    (ht : t ∈ G.V) (hL : 0 < L) (hT : (G.trees t).Nonempty)
    (hall : ∀ v ∈ G.V, ∃ i ≤ L, x i = v)
    (hnd : ¬ ∃ i, 0 < i ∧ i < L ∧ (G.a (x i) = x i ∨ G.a (x i) = x (i+1)) ∧
      (G.b (x i) = x i ∨ G.b (x i) = x (i+1))) :
    (G.trees m).Nonempty ∧ G.Power t m := by
  have xmem := walk_mem mw.walk (by rw [mw.start]; exact ht)
  have hV : G.V = (range (L+1)).image x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := hall y hy
      exact mem_image_of_mem x (mem_range.mpr (by omega))
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact xmem i (by have := mem_range.mp hi; omega)
  have hx := mw.injOn
  set H := G.relabel x L hV with hH
  have injE : ∀ j k, j ≤ L → k ≤ L → (x j = x k ↔ j = k) := fun j k hj hk =>
    ⟨fun e => hx (mem_coe.mpr (mem_range.mpr (by omega))) (mem_coe.mpr (mem_range.mpr (by omega))) e,
     fun e => by rw [e]⟩
  have ha : ∀ i ≤ L, x (H.a i) = G.a (x i) ∧ H.a i ≤ L := fun i hi => by
    have s := idx_spec hV (G.ha _ (xmem i hi))
    exact ⟨s.2, Nat.lt_succ_iff.mp s.1⟩
  have hb : ∀ i ≤ L, x (H.b i) = G.b (x i) ∧ H.b i ≤ L := fun i hi => by
    have s := idx_spec hV (G.hb _ (xmem i hi))
    exact ⟨s.2, Nat.lt_succ_iff.mp s.1⟩
  have hedgeA : ∀ i ≤ L, H.a i ≤ i+1 := fun i hi =>
    mw.edge (ha i hi).2 (Or.inl (ha i hi).1)
  have hedgeB : ∀ i ≤ L, H.b i ≤ i+1 := fun i hi =>
    mw.edge (hb i hi).2 (Or.inr (hb i hi).1)
  have hfwd : ∀ i < L, H.a i = i+1 ∨ H.b i = i+1 := by
    intro i hi
    rcases mw.walk i hi with e | e
    · left
      rw [← injE _ _ (ha i hi.le).2 (by omega), (ha i hi.le).1, e]
    · right
      rw [← injE _ _ (hb i hi.le).2 (by omega), (hb i hi.le).1, e]
  have hTH : (H.trees 0).Nonempty := by
    rw [← mw.start, trees_relabel hV hx (show 0 < L+1 by omega)] at hT
    obtain ⟨S, hS⟩ := hT
    obtain ⟨S'', h'', -⟩ := mem_image.mp hS
    exact ⟨S'', h''⟩
  have sh : H.LadderShape L := by
    refine ⟨rfl, hL, ?_, ?_⟩
    · intro i h0 hi
      have nd : ¬((G.a (x i) = x i ∨ G.a (x i) = x (i+1)) ∧
          (G.b (x i) = x i ∨ G.b (x i) = x (i+1))) := fun h => hnd ⟨i, h0, hi, h.1, h.2⟩
      rw [← (ha i hi.le).1, ← (hb i hi.le).1,
        injE _ _ (ha i hi.le).2 hi.le, injE _ _ (ha i hi.le).2 (by omega),
        injE _ _ (hb i hi.le).2 hi.le, injE _ _ (hb i hi.le).2 (by omega)] at nd
      have := hedgeA i hi.le
      have := hedgeB i hi.le
      have := hfwd i hi
      omega
    · obtain ⟨S, hS⟩ := hTH
      have r := (mem_trees.mp hS).2 L (mem_range.mpr (by omega))
      by_cases c1 : H.a L < L
      · exact Or.inl c1
      by_cases c2 : H.b L < L
      · exact Or.inr c2
      exfalso
      have e1 : H.a L = L := by have := (ha L le_rfl).2; omega
      have e2 : H.b L = L := by have := (hb L le_rfl).2; omega
      apply reach_closed r (· = L) _ (by omega) rfl
      intro z hz
      rw [hz]
      unfold step
      rw [if_neg (by omega)]
      split_ifs
      · exact e2
      · exact e1
  have hTm : (G.trees m).Nonempty := by
    rw [← mw.fin, trees_relabel hV hx (show L < L+1 by omega)]
    obtain ⟨S, hS⟩ := tree_top (H := H) rfl hfwd
    exact ⟨_, mem_image_of_mem _ hS⟩
  refine ⟨hTm, ?_⟩


  intro X b C law
  have xl : 1 ≤ X := by linarith [law.x2]
  have xp : 0 < X := by linarith
  have cp := zero_lt_one.trans_le law.cl
  have sz : G.V.card=L+1 := by rw [hV,card_image_of_injOn hx,card_range]
  let F := (range L).filter (fun i => H.a i ≠ i+1)
  let J := (sites (ladLab H L) (L+1)).erase L
  have hF : F ∈ H.trees L := forward_tree rfl hfwd
  have sub : J ∪ F ⊆ range L := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with h|h
    · have a := (mem_Ioo.mp (mem_filter.mp (mem_of_mem_erase h)).1).2
      have := ne_of_mem_erase h
      omega
    · exact mem_range.mp (mem_filter.mp h).1
  have dis : Disjoint J F := by
    apply disjoint_left.mpr
    intro i hi h
    have a := mem_range.mp (mem_filter.mp h).1
    have k := (hfwd i a).resolve_left (mem_filter.mp h).2
    have q := (mem_filter.mp (mem_of_mem_erase hi)).2
    simp [ladLab,a,k] at q
  have len : J.card+F.card ≤ L := by
    simpa only [card_union_of_disjoint dis,card_range] using card_le_card sub
  have ep (u : ℝ) : G.Pw t u = P (ladS H L) (ladLab H L) u (L+1) := by
    have e : G.Pw t u = ∑ S ∈ H.trees 0, u ^ S.card := by
      unfold Pw
      rw [← mw.start]
      exact sum_relabel hV hx (show 0 < L+1 by omega) (fun k => u ^ k)
    rw [e,trees_ladder sh,sum_image (bset_inj _)]
    rfl
  have em : G.Pw m X⁻¹ = ∑ S ∈ H.trees L, X⁻¹ ^ S.card := by
    unfold Pw
    rw [← mw.fin]
    exact sum_relabel hV hx (show L < L+1 by omega) (fun k => X⁻¹ ^ k)
  have low : X^J.card ≤ X^L*G.Pw m X⁻¹ := by
    rw [em]
    calc
      _ = X^(J.card+F.card)*X⁻¹^F.card := by
        rw [pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ xl len)
        (single_le_sum (f:=fun S : Finset ℕ => X⁻¹^S.card) (fun _ _ => by positivity) hF)
        (by positivity) (by positivity)
  rw [ep,ep,sz,Nat.add_sub_cancel]
  apply (top_pin law sh).trans
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) low (sub_nonneg.mpr law.bl.le))
    (mul_nonneg (by positivity) (rpow_nonneg (Pnn xp.le) _))

theorem claim : ∀ n, Claim n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn t m ht hm hT hconn
  by_cases htm : t = m
  · subst htm
    exact ⟨hT, same_root G t hT⟩
  obtain ⟨L, x, mw⟩ := exists_minWalk hconn
  have hL : 0 < L := by
    by_contra h
    have e : L = 0 := by omega
    have := mw.fin
    rw [e, mw.start] at this
    exact htm this
  have xmem := walk_mem mw.walk (by rw [mw.start]; exact ht)
  by_cases off : ∃ v ∈ G.V, ∀ i ≤ L, x i ≠ v
  · obtain ⟨v, hv, hoff⟩ := off
    refine elim_case ih hn ht hm hv
      (fun e => hoff 0 (Nat.zero_le _) (mw.start.trans e.symm))
      (fun e => hoff L le_rfl (mw.fin.trans e.symm)) ?_ hT
    intro c h1 h2
    exact ⟨L, x, mw.start, mw.fin, walk_elim mw.walk hoff⟩
  push_neg at off
  by_cases dbl : ∃ i, 0 < i ∧ i < L ∧ (G.a (x i) = x i ∨ G.a (x i) = x (i+1)) ∧
      (G.b (x i) = x i ∨ G.b (x i) = x (i+1))
  · obtain ⟨i, hi0, hiL, hA, hB⟩ := dbl
    have hvt : x i ≠ t := by
      rw [← mw.start]
      exact (mw.inj hi0 hiL.le).symm
    have hvm : x i ≠ m := by
      rw [← mw.fin]
      exact mw.inj hiL le_rfl
    refine elim_case ih hn ht hm (xmem i hiL.le) hvt hvm ?_ hT
    intro c h1 h2
    have hc : G.lbl c (x i) = x i ∨ G.lbl c (x i) = x (i+1) := by
      cases c
      · simpa [lbl] using hA
      · simpa [lbl] using hB
    rcases hc with e | e
    · exact absurd e h2
    · exact conn_skip mw hi0 hiL e
  · exact ladder_case mw ht hL hT off dbl



end SharpT.Graph.PowerProof
