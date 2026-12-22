import Frontier.IntFinal
import Mathlib.Analysis.Calculus.Deriv.Inverse
noncomputable section
namespace SharpT.Full
open Frontier.Nine Frontier.Nine.AnyWindow Frontier.Integers Finset Real Filter Topology
set_option maxHeartbeats 600000
variable {k : ℕ} {x : ℝ}

/-- The inverse of t ↦ t + t² + ... + t^k is v ↦ v / L(v,k). -/
lemma root_smooth (hk : 0 < k) (hx : 0 < x) :
    DifferentiableAt ℝ (fun v => L v k) x := by
  let F := fun t : ℝ => ∑ i ∈ range k, t^(i+1)
  let g := fun v : ℝ => v / L v k
  have h : 0 < g x := div_pos hx (lp hx hk)
  have cg : ContinuousAt g x := continuousAt_id.div (contRoot hk hx) (lp hx hk).ne'
  have inv : ∀ᶠ t in 𝓝 x, F (g t) = t := by
    filter_upwards [lt_mem_nhds hx] with t ht
    have e : ∑ i ∈ range k, g t ^ i = L t k := (specL ht hk).2
    unfold F
    simp only [pow_succ, ← sum_mul, e]
    exact mul_div_cancel₀ _ (lp ht hk).ne'
  have df : HasDerivAt F (∑ i ∈ range k, ((i+1:ℕ):ℝ) * g x ^ i) (g x) :=
    HasDerivAt.sum (A := fun i : ℕ => fun t : ℝ => t^(i+1))
      (A' := fun i => ((i+1:ℕ):ℝ) * g x ^ i) (fun i _ => hasDerivAt_pow (i+1) (g x))
  have pos : 0 < ∑ i ∈ range k, ((i+1:ℕ):ℝ) * g x ^ i :=
    sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr hk.ne')
  have dg := (HasDerivAt.of_local_left_inverse cg df pos.ne' inv).differentiableAt
  refine (differentiableAt_id.div dg h.ne').congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  change L t k = t / (t / L t k)
  have hl := lp ht hk
  field_simp

lemma smooth_prediction (hk : 0 < k) (hx : 0 < x) :
    DifferentiableAt ℝ (fun v => prediction v k) x := by
  have d := sub_pos.mpr (log_lt_log (lp hx hk) (grow hx hk))
  have a := (root_smooth hk hx).log (lp hx hk).ne'
  have b := (root_smooth (Nat.succ_pos k) hx).log (lp hx (Nat.succ_pos k)).ne'
  have i : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) x :=
    ((hasDerivAt_id' x).inv hx.ne').differentiableAt
  have c := ((root_smooth hk (inv_pos.mpr hx)).comp x i).log (lp (inv_pos.mpr hx) hk).ne'
  have e := ((root_smooth (Nat.succ_pos k) (inv_pos.mpr hx)).comp x i).log
    (lp (inv_pos.mpr hx) (Nat.succ_pos k)).ne'
  have l := (hasDerivAt_log hx.ne').differentiableAt
  exact ((l.add c).add (((e.sub c).div (b.sub a) d.ne').mul (l.sub a))).div_const _
end SharpT.Full
