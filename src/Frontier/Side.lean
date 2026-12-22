import Frontier.Visits
import Frontier.Flow
noncomputable section
namespace SharpT.Graph
open Real Finset Frontier
variable {G : Graph} {R : Finset ℕ} {p x b C : ℝ}

def budget (x b C : ℝ) (N : ℕ) := log 4 + 2*log N + (N/2+1:ℝ)*price x b C + log x

set_option maxHeartbeats 900000 in
lemma side (law : Law x b C) (irr : G.Irred) (hp : 0 < p) (hq : 0 < 1-p) (e : x*(1-p)=p)
    (sub : R ⊆ G.V) (small : 2*R.card ≤ G.V.card)
    (inside : ∀ t ∈ R, G.pi0 p t ≤ G.pi1 p t)
    (outside : ∀ t ∈ G.V \ R, G.pi1 p t ≤ G.pi0 p t) :
    -log (G.Pe p) ≤ budget x b C G.V.card := by
  classical
  let N := G.V.card
  let μ := G.pi1 p
  let ν := G.pi0 p
  let ε := 2*G.Pe p
  let W := exp ((N/2+1:ℝ)*price x b C)
  have hn : 0 < G.V.card := card_pos.mpr irr.1
  have np : (1:ℝ) ≤ N := by exact_mod_cast hn
  have np' : (0:ℝ) < N := by linarith
  have xl : 1 ≤ x := by linarith [law.x2]
  have xp : 0 < x := by linarith
  have wp : 1 ≤ W := one_le_exp_iff.mpr (mul_nonneg (by positivity) (price_nn law))
  have wp' := zero_lt_one.trans_le wp
  have pe := Pe_pos irr hp (by linarith)
  have ep : 0 < ε := mul_pos (by norm_num) pe
  have hμ : ∀ t ∈ G.V, 0 < μ t := fun _ h => norm_pos irr hp hq h
  have hν : ∀ t ∈ G.V, 0 < ν t := fun _ h => norm_pos irr hq hp h
  have sμ : G.Stat p (1-p) μ := stat_norm (by ring)
  have sν : G.Stat (1-p) p ν := stat_norm (by ring)
  have size : (R.card:ℝ) ≤ N/2 := by
    have : (2:ℝ)*R.card ≤ N := by exact_mod_cast small
    linarith
  obtain ⟨m,hm,out⟩ : ∃ m ∈ G.V, m ∉ R := by
    by_contra! h
    have : G.V ⊆ R := fun _ a => h _ a
    have := card_le_card this
    omega
  have mass : (∑ y ∈ G.V \ R, μ y) + (∑ y ∈ R, ν y) = ε := by
    unfold ε Pe
    rw [← sum_sdiff sub]
    have a : (∑ y ∈ G.V \ R, min (ν y) (μ y)) = ∑ y ∈ G.V \ R, μ y :=
      sum_congr rfl fun y hy => min_eq_right (outside y hy)
    have d : (∑ y ∈ R, min (ν y) (μ y)) = ∑ y ∈ R, ν y :=
      sum_congr rfl fun y hy => min_eq_left (inside y hy)
    change _ = 2*(1/2*((∑ y ∈ G.V \ R, min (ν y) (μ y)) + ∑ y ∈ R, min (ν y) (μ y)))
    rw [a,d]; ring
  have outnn := sum_nonneg (s:=G.V \ R) (f:=μ) (fun y h => (hμ y (mem_sdiff.mp h).1).le)
  have inn := sum_nonneg (s:=R) (f:=ν) (fun y h => (hν y (sub h)).le)
  have low : ∑ y ∈ G.V \ R, μ y ≤ ε := by linarith only [mass,inn]
  have point (t : ℕ) (ht : t ∈ R) : μ t ≤ N*(W*x*ε) := by
    have vt : ν t ≤ ε :=
      (single_le_sum (f:=ν) (fun y hy => (hν y (sub hy)).le) ht).trans (by linarith only [mass,outnn])
    have r := resolve irr sub hm out hq hp (by ring) hν sν ht
    rw [resolve irr sub hm out hp hq (by ring) hμ sμ ht]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show (R.card:ℝ) ≤ N by linarith) (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have v : G.flux (1-p) p ν R i*G.visits R m (1-p) p i t ≤ ε := by
      apply le_trans _ vt
      rw [r]
      exact single_le_sum (f:=fun j => G.flux (1-p) p ν R j*G.visits R m (1-p) p j t)
        (fun j _ => mul_nonneg (flux_nn hq hp hν R j) (visits_nn hq hp)) hi
    have h := visits_bound law irr sub hm out hp hq e ht i
    exact combine_flow law (flux_nn hp hq hμ R i) (visits_nn hp hq) (visits_nn hq hp)
      wp'.le ep ((flux_le hp hq (by ring) hμ R i).trans low)
      (flux_change hp hq e xl hμ outside i) v (h.trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (add_le_add_right size 1) (price_nn law)))
        (rpow_nonneg (visits_nn hq hp) _)))
  have total : (∑ y ∈ G.V \ R, μ y) + (∑ y ∈ R, μ y) = 1 := by
    rw [sum_sdiff sub]; exact norm_sum irr hp hq
  have a := sum_le_sum point
  rw [sum_const,nsmul_eq_mul] at a
  have d : 1 ≤ (N:ℝ)^2 * W*x := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ np) wp) xl
  have h : 1 ≤ 4*(N:ℝ)^2*W*x*G.Pe p := by
    have u := mul_le_mul_of_nonneg_right (show (R.card:ℝ) ≤ N by linarith) (show 0 ≤ (N:ℝ)*(W*x*ε) by positivity)
    have k := le_mul_of_one_le_left ep.le d
    unfold ε at *
    linarith only [low,total,a,u,k]
  have j := log_le_log zero_lt_one h
  rw [log_one,log_mul (by positivity) pe.ne',log_mul (by positivity) xp.ne',
    log_mul (by positivity) wp'.ne',log_mul (by norm_num) (by positivity),log_pow,
    Nat.cast_ofNat,show log W=(N/2+1:ℝ)*price x b C from log_exp _] at j
  change -log (G.Pe p) ≤ budget x b C N
  unfold budget
  linarith only [j]
end SharpT.Graph
