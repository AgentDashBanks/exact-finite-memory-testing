import SharpT.RecTree
import SharpT.Achievable
noncomputable section
namespace SharpT.Graph
open Finset Real Grade Reciprocal
variable {G : Graph}

lemma rev_sum (H : Graph) {x : ℕ} (hx : x ∈ H.V) {w : ℝ} (hw : 0 < w)
    (hT : (H.trees x).Nonempty) :
    log (∑ S ∈ H.trees x, w ^ ((H.V.erase x).card - S.card)) =
      (H.V.erase x).card * log w + log (H.Pw x w⁻¹) := by
  have pos : 0 < H.Pw x w⁻¹ := sum_pos (fun _ _ => pow_pos (inv_pos.mpr hw) _) hT
  rw [← log_pow,← log_mul (by positivity) pos.ne']
  congr 1
  unfold Pw
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [inv_pow,← div_eq_mul_inv,pow_sub₀ _ hw.ne' (card_le_card (mem_trees.mp hS).1),div_eq_mul_inv]

theorem exact_stationary (hirr : G.Irred) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    -log (G.Pe p) ≤ rate (p/(1-p)) * (G.V.card - 1) +
      log (2 * G.V.card) + log (p/(1-p))/2 := by
  classical
  have hq : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  set δ := log (p/(1-p)) with hδdef
  have hδ : 0 < δ := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have hw : (1-p)/p = exp (-δ) := by
    rw [hδdef, exp_neg, exp_log (div_pos hp0 hq), inv_div]
  set w := exp (-δ)
  set N := G.V.card
  have hVne := hirr.1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast card_pos.mpr hVne
  set n := N - 1
  have hn : ∀ x ∈ G.V, (G.V.erase x).card = n := fun x hx => card_erase_of_mem hx
  have hnR : ((n : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by exact_mod_cast hN1)]; simp
  -- trees everywhere
  have hT : ∀ x ∈ G.V, (G.trees x).Nonempty := fun x hx =>
    tree_exists hx (fun u hu => hirr.2 u hu x hx)
  have hTs : ∀ x ∈ G.V, (G.swap.trees x).Nonempty := fun x hx => by
    rw [swap_trees]; exact (hT x hx).image _
  set A : ℕ → ℝ := fun x => G.Pw x w
  set B : ℕ → ℝ := fun x => G.swap.Pw x w
  have hA : ∀ x ∈ G.V, 0 < A x := fun x hx => sum_pos (fun S _ => pow_pos (exp_pos _) _) (hT x hx)
  have hB : ∀ x ∈ G.V, 0 < B x := fun x hx =>
    sum_pos (fun S _ => pow_pos (exp_pos _) _) (hTs x hx)
  set ZA := ∑ y ∈ G.V, A y
  set ZB := ∑ y ∈ G.V, B y
  have e1 : ∀ x ∈ G.V, G.pi1 p x = A x / ZA := fun x hx => by rw [pi1_eq hp0 hx, hw]
  have e0 : ∀ x ∈ G.V, G.pi0 p x = B x / ZB := fun x hx => by rw [pi0_eq hp0 hx, hw]
  have hZA : 0 < ZA := sum_pos hA hVne
  have hZB : 0 < ZB := sum_pos hB hVne
  -- extreme states
  obtain ⟨t, ht, htmax⟩ := exists_max_image G.V A hVne
  obtain ⟨b, hb, hbmax⟩ := exists_max_image G.V B hVne
  have ZAle : ZA ≤ N * A t := by
    have := sum_le_card_nsmul G.V A (A t) htmax
    rw [nsmul_eq_mul] at this; exact this
  have ZBle : ZB ≤ N * B b := by
    have := sum_le_card_nsmul G.V B (B b) hbmax
    rw [nsmul_eq_mul] at this; exact this
  -- the undecided state
  have hpi1 : ∀ x ∈ G.V, 0 < G.pi1 p x := fun x hx => by rw [e1 x hx]; exact div_pos (hA x hx) hZA
  have hpi0 : ∀ x ∈ G.V, 0 < G.pi0 p x := fun x hx => by rw [e0 x hx]; exact div_pos (hB x hx) hZB
  have s1 : ∑ x ∈ G.V, G.pi1 p x = 1 := by
    rw [sum_congr rfl e1]; simp_rw [div_eq_mul_inv]; rw [← sum_mul]; exact mul_inv_cancel₀ hZA.ne'
  have s0 : ∑ x ∈ G.V, G.pi0 p x = 1 := by
    rw [sum_congr rfl e0]; simp_rw [div_eq_mul_inv]; rw [← sum_mul]; exact mul_inv_cancel₀ hZB.ne'
  have st1 : G.Stat p (1-p) (G.pi1 p) := stat_norm (by ring)
  have st0 : G.Stat (1-p) p (G.pi0 p) := stat_norm (by ring)
  obtain ⟨m, hm, hcut⟩ := cut hirr hp hp1 hpi0 hpi1 s0 s1 st0 st1
  -- Bayes error
  have hPe : ∀ x ∈ G.V, (1/2) * min (G.pi0 p x) (G.pi1 p x) ≤ G.Pe p := fun x hx => by
    unfold Pe
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact single_le_sum (f := fun x => min (G.pi0 p x) (G.pi1 p x))
      (fun y hy => le_min (hpi0 y hy).le (hpi1 y hy).le) hx
  have hPe0 : 0 < G.Pe p := lt_of_lt_of_le
    (mul_pos (by norm_num) (lt_min (hpi0 t ht) (hpi1 t ht))) (hPe t ht)
  set y := -log (G.Pe p) with hydef
  set Ld := log (2 * N) with hLdef
  have hL0 : 0 ≤ Ld := log_nonneg (by linarith)
  have hLd : Ld = log 2 + log N := log_mul (by norm_num) (by linarith)
  have hlogN : 0 ≤ log (N:ℝ) := log_nonneg hN1

  have hw0 : 0 < w := exp_pos _
  have hw1 : w < 1 := exp_lt_one_iff.mpr (by linarith)
  have ha := (reference hw0 hw1).az
  have rt : rate (p/(1-p)) = δ/2*(1+1/alpha w) := by
    unfold rate alpha
    rw [← hw,← inv_div p (1-p),inv_inv,one_div,inv_div,inv_div]
  have hbase : Ld ≤ rate (p/(1-p)) * ((N:ℝ)-1) + Ld + δ/2 := by
    have r := rate_pos ((one_lt_div hq).mpr (show 1-p < p by linarith))
    linarith [mul_nonneg r.le (sub_nonneg.mpr hN1)]
  -- logs of the stationary masses
  have lpi1 : ∀ x ∈ G.V, log (G.pi1 p x) = log (A x) - log ZA := fun x hx => by
    rw [e1 x hx, log_div (hA x hx).ne' hZA.ne']
  have lpi0 : ∀ x ∈ G.V, log (G.pi0 p x) = log (B x) - log ZB := fun x hx => by
    rw [e0 x hx, log_div (hB x hx).ne' hZB.ne']
  have lZA : log ZA ≤ log N + log (A t) := by
    rw [← log_mul (by linarith) (hA t ht).ne']; exact log_le_log hZA ZAle
  have lZB : log ZB ≤ log N + log (B b) := by
    rw [← log_mul (by linarith) (hB b hb).ne']; exact log_le_log hZB ZBle
  have lZA' : log (A t) ≤ log ZA := log_le_log (hA t ht) (single_le_sum (fun y hy => (hA y hy).le) ht)
  have lZB' : log (B b) ≤ log ZB := log_le_log (hB b hb) (single_le_sum (fun y hy => (hB y hy).le) hb)
  have lhalf : ∀ z, 0 < z → log ((1/2) * z) = -log 2 + log z := fun z hz => by
    rw [log_mul (by norm_num) hz.ne', one_div, log_inv]
  -- case split on the extreme states
  by_cases c1 : G.pi1 p t < G.pi0 p t
  · have h := hPe t ht
    rw [min_eq_right c1.le] at h
    have : 1 / N ≤ G.pi1 p t := by
      rw [e1 t ht, div_le_div_iff₀ (by linarith) hZA]; linarith
    have hy : y ≤ Ld := by
      have l := log_le_log (mul_pos (by norm_num) (by positivity)) (le_trans (mul_le_mul_of_nonneg_left this (by norm_num)) h)
      rw [lhalf _ (by positivity), one_div, log_inv] at l
      linarith
    rw [← hnR] at hbase ⊢
    linarith
  by_cases c2 : G.pi0 p b < G.pi1 p b
  · have h := hPe b hb
    rw [min_eq_left c2.le] at h
    have : 1 / N ≤ G.pi0 p b := by
      rw [e0 b hb, div_le_div_iff₀ (by linarith) hZB]; linarith
    have hy : y ≤ Ld := by
      have l := log_le_log (mul_pos (by norm_num) (by positivity)) (le_trans (mul_le_mul_of_nonneg_left this (by norm_num)) h)
      rw [lhalf _ (by positivity), one_div, log_inv] at l
      linarith
    rw [← hnR] at hbase ⊢
    linarith
  push_neg at c1 c2
  -- Step 1
  have pt := hPe t ht
  rw [min_eq_left c1] at pt
  have pb := hPe b hb
  rw [min_eq_right c2] at pb
  have lpt := log_le_log (mul_pos (by norm_num) (hpi0 t ht)) pt
  have lpb := log_le_log (mul_pos (by norm_num) (hpi1 b hb)) pb
  rw [lhalf _ (hpi0 t ht), lpi0 t ht] at lpt
  rw [lhalf _ (hpi1 b hb), lpi1 b hb] at lpb

  have Bsum : ∀ x ∈ G.V, B x = ∑ S ∈ G.trees x, w ^ ((G.V.erase x).card - S.card) := by
    intro x _
    show G.swap.Pw x w = _
    unfold Pw
    exact sum_swap x (fun k => w ^ k)
  have Asum : ∀ x ∈ G.V, A x = ∑ S ∈ G.swap.trees x, w ^ ((G.swap.V.erase x).card - S.card) := by
    intro x _
    show G.Pw x w = _
    rw [sum_swap x (fun k => w ^ ((G.swap.V.erase x).card - k))]
    unfold Pw
    apply sum_congr rfl
    intro S hS
    congr 1
    show S.card = (G.V.erase x).card - ((G.V.erase x).card - S.card)
    have := card_le_card (mem_trees.mp hS).1
    omega

  -- Step 2 at the undecided state
  have pm := hPe m hm
  have lmin : log (min (G.pi0 p m) (G.pi1 p m)) ≥
      (log (G.pi0 p m) + log (G.pi1 p m) - δ) / 2 := by
    have hc := abs_le.mp hcut
    rcases min_cases (G.pi0 p m) (G.pi1 p m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have lpm := log_le_log (mul_pos (by norm_num) (lt_min (hpi0 m hm) (hpi1 m hm))) pm
  rw [lhalf _ (lt_min (hpi0 m hm) (hpi1 m hm))] at lpm
  rw [lpi0 m hm, lpi1 m hm] at lmin
  have CS := tree_cs G m δ
  rw [← Bsum m hm, hn m hm] at CS
  set T := ((G.trees m).card : ℝ)
  have hT1 : 1 ≤ T := Nat.one_le_cast.mpr (card_pos.mpr (hT m hm))
  have lCS : 2 * log T - δ * n ≤ log (A m) + log (B m) := by
    have l := log_le_log (mul_pos (by positivity) (exp_pos _)) CS
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (hA m hm).ne' (hB m hm).ne',
      log_pow] at l
    push_cast at l
    linarith

  have tb1 := dual_log ht hm (hT t ht) (hirr.2 t ht m hm) hw0 hw1
  have tb2 := dual_log (G := G.swap) hb hm (hTs b hb) (conn_swap.mpr (hirr.2 b hb m hm)) hw0 hw1
  rw [card_swap] at tb2
  have l1 := rev_sum G ht hw0 (hT t ht)
  have l2 := rev_sum G.swap hb hw0 (hTs b hb)
  rw [← Bsum t ht,hn t ht,show log w = -δ by exact log_exp _] at l1
  rw [← Asum b hb,show (G.swap.V.erase b).card = n from hn b hb,
    show log w = -δ by exact log_exp _] at l2
  let F := log (A t)+log (B b)-2*log T
  let D := δ*(n:ℝ)
  let Y := y-Ld-δ/2
  let K := log (G.Pw t w⁻¹)+log (G.swap.Pw b w⁻¹)-2*log T
  have dual : alpha w*F ≤ K := by
    change alpha w*(log (A t)-log T) ≤ _ - log T at tb1
    change alpha w*(log (B b)-log T) ≤ _ - log T at tb2
    unfold F K
    linarith only [tb1,tb2]
  have spread : 2*Y ≤ 2*D+F-K := by
    unfold Y D F K
    linarith only [hLd,hydef,lpt,lpb,lZA,lZB,l1,l2,hδ]
  have middle : 2*Y ≤ D+F := by
    unfold Y D F
    linarith only [hLd,hydef,lmin,lpm,lCS,lZA,lZB]
  have fin := eliminate ha dual spread middle
  unfold Y D at fin
  rw [hnR] at fin
  rw [rt]
  linarith only [fin]
end SharpT.Graph
