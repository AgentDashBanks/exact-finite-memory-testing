import Frontier.Formula
import Frontier.Hull
noncomputable section
namespace SharpT.Frontier
open Grade Real Graph Filter Topology
variable {x p : ℝ}

/-- The two coordinates used here are g−D and f+D in the notation of the note. -/
theorem exact_blocks (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) (xl : 2 ≤ x) :
    IsGreatest (Prod.snd '' {y ∈ whole x | y.1 ≤ 0}) (2*exponent p) := by
  classical
  let S := {y : Point | y.2 ≤ 2*exponent p + max 0 y.1}
  have closed : IsClosed S := isClosed_le continuous_snd
    (continuous_const.add (continuous_const.max continuous_fst))
  have sub : whole x ⊆ S := by
    apply closure_minimal _ closed
    intro y hy
    obtain ⟨m,h⟩ := Set.mem_iUnion.mp hy
    have z : y ∈ hull x (m+1) := by
      apply convexHull_mono (s:=cloud x m) _ h
      rintro _ ⟨i,hi,hm,u⟩
      exact ⟨i,hi,by omega,u⟩
    have b := support_hull xl (Nat.succ_pos m) z
    change y.2 ≤ 2*exponent p+max 0 y.1
    linarith [(certificate hp hp1 e xl (Nat.succ_pos m)).1]
  have seq (n : ℕ) := fin_witness xl (Nat.succ_pos n)
  choose d hd hk using seq
  obtain ⟨r,hr,φ,strict,lim⟩ := isCompact_Icc.tendsto_subseq hd
  have a : Tendsto (fun n => best x (φ n+1)) atTop (𝓝 (2*exponent p)) := by
    have t : Tendsto (fun n => φ n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ (φ n)) strict.tendsto_atTop
    have k := ((block_limit hp hp1 e xl).comp t).const_mul (2:ℝ)
    simpa only [Function.comp_def,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using k
  have u : (r,2*exponent p) ∈ whole x := by
    apply isClosed_closure.mem_of_tendsto (lim.prodMk_nhds a)
    exact Eventually.of_forall (fun n => subset_closure (Set.mem_iUnion.mpr ⟨φ n+1,hk (φ n)⟩))
  refine ⟨⟨_,⟨u,hr.2⟩,rfl⟩,?_⟩
  rintro _ ⟨y,⟨hy,l⟩,rfl⟩
  have z : y.2 ≤ 2*exponent p+max 0 y.1 := sub hy
  simpa [max_eq_left l] using z

theorem all_machine_limits (hp : 1/2 < p) (hp1 : p < 1) :
    Tendsto (fun N : ℕ => -log (OPT p N)/N) atTop (𝓝 (exponent p)) := by
  rcases le_or_gt p (2/3) with h|h
  · rw [rate_exact hp h]
    exact rate_limit hp h
  · have q : 0 < 1-p := by linarith
    exact machine_limit hp hp1 (div_mul_cancel₀ _ q.ne')
      ((le_div_iff₀ q).mpr (by linarith))
end SharpT.Frontier
