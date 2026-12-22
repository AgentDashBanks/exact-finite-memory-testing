import RelaxStart
noncomputable section
namespace SharpT.Frontier.Nine.Ordering.Support.Relax
open Real Filter Topology Grade AnyWindow
set_option maxHeartbeats 4000000
variable {t l u c a b d : ℝ} {f g : ℝ → ℝ}
open Finset

variable {m : ℕ} {w : Fin m → ℝ}
def Mix (w : Fin m → ℝ) (x : ℝ) (r : Fin m → ℝ) := x = ∑ i, w i * r i

lemma Mix.add {r s : Fin m → ℝ} (h : Mix w a r) (e : Mix w b s) :
    Mix w (a+b) (fun i => r i + s i) := by
  simp only [Mix,mul_add,sum_add_distrib] at *
  rw [h,e]

lemma Mix.scale {r : Fin m → ℝ} (h : Mix w a r) (v : ℝ) :
    Mix w (v*a) (fun i => v*r i) := by
  unfold Mix at *
  rw [h,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma Mix.bound {r s : Fin m → ℝ} (h : Mix w a r) (e : Mix w b s)
    (wp : ∀ i, 0 ≤ w i) (bp : 0 < b) (sp : ∀ i, 0 < s i)
    (d : ∀ i, r i / s i ≤ c) : a / b ≤ c := by
  rw [div_le_iff₀ bp]
  unfold Mix at *
  rw [h,e,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (sp i)).mp (d i)) (wp i)

lemma extremes [NeZero m] {r s : Fin m → ℝ} (h : Mix w a r) (e : Mix w b s)
    (wp : ∀ i, 0 ≤ w i) (ap : 0 < a) (bp : 0 < b) (rp : ∀ i, 0 < r i) (sp : ∀ i, 0 < s i)
    (d : ℝ) :
    (∃ i, log a - log b - d ≤ log (r i) - log (s i) - d) ∧
    (∃ i, log (r i) - log (s i) - d ≤ log a - log b - d) := by
  obtain ⟨i,_,k⟩ := exists_max_image univ (fun j => r j / s j) univ_nonempty
  obtain ⟨j,_,l⟩ := exists_max_image univ (fun j => s j / r j) univ_nonempty
  have x := log_le_log (div_pos ap bp) (h.bound e wp bp sp (fun v => k v (mem_univ v)))
  have y := log_le_log (div_pos bp ap) (e.bound h wp ap rp (fun v => l v (mem_univ v)))
  rw [log_div ap.ne' bp.ne',log_div (rp i).ne' (sp i).ne'] at x
  rw [log_div bp.ne' ap.ne',log_div (sp j).ne' (rp j).ne'] at y
  exact ⟨⟨i,by linarith⟩,⟨j,by linarith⟩⟩

end SharpT.Frontier.Nine.Ordering.Support.Relax
