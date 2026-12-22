import SharpT.Machine
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! The problem as posed in the paper (Introduction, "The problem"): the two-sided error
    `E_D = max_θ max_{s₀} limsup_T (1/T) Σ_{t=1}^T Pr(g(S_t) ≠ θ)`, `OPT_N = min_D E_D`,
    `E_det = liminf_N -(1/N) ln OPT_N`. We prove `E_D ≥ P_e` of a closed class (via the
    uniqueness of stationary laws and Cesàro limits), hence
    `E_det ≤ δ - δ²/(C* + 2δ)` (Theorem `thm:Esecond`, first display). -/
noncomputable section
namespace SharpT
open Finset Real Filter Topology

namespace Graph
variable {G : Graph}

/-! ### The chain -/

/-- Probability of label `c` (`true` = B = input 0) when the truth is `θ`. -/
def Pin (p : ℝ) (θ : Bool) : Bool → ℝ := if θ then pc p (1-p) else pc (1-p) p

lemma Pin_true (p : ℝ) : Pin p true = pc p (1-p) := rfl
lemma Pin_false (p : ℝ) : Pin p false = pc (1-p) p := rfl

lemma Pin_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ c : Bool) : 0 < Pin p θ c := by
  cases θ <;> cases c <;> simp [Pin, pc] <;> linarith

lemma Pin_sum (p : ℝ) (θ : Bool) : ∑ c : Bool, Pin p θ c = 1 := by
  cases θ <;> simp [Pin, pc, Fintype.sum_bool]

/-- Law of the state at time `t`, from start `s₀`, under truth `θ`. -/
def dist (G : Graph) (p : ℝ) (θ : Bool) (s0 : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun x => if x = s0 then 1 else 0
  | t+1 => fun x => ∑ y ∈ G.V, ∑ c : Bool,
      if G.lbl c y = x then G.dist p θ s0 t y * Pin p θ c else 0

/-- `Pr(g(S_t) ≠ θ)`. -/
def wrong (G : Graph) (p : ℝ) (g : ℕ → Bool) (θ : Bool) (s0 t : ℕ) : ℝ :=
  ∑ x ∈ G.V, if g x = θ then 0 else G.dist p θ s0 t x

/-- `(1/T) Σ_{t=1}^T Pr(g(S_t) ≠ θ)`. -/
def errT (G : Graph) (p : ℝ) (g : ℕ → Bool) (θ : Bool) (s0 T : ℕ) : ℝ :=
  (∑ t ∈ range T, G.wrong p g θ s0 (t+1)) / T

def errLim (G : Graph) (p : ℝ) (g : ℕ → Bool) (θ : Bool) (s0 : ℕ) : ℝ :=
  limsup (fun T => G.errT p g θ s0 T) atTop

/-- The two-sided error `E_D` of the machine with readout `g`. -/
def ED (G : Graph) (p : ℝ) (g : ℕ → Bool) : ℝ :=
  sSup {e | ∃ θ : Bool, ∃ s0 ∈ G.V, e = G.errLim p g θ s0}

end Graph

/-- `OPT_N`: the least two-sided error over all `N`-state machines and readouts. -/
def OPT (p : ℝ) (N : ℕ) : ℝ :=
  sInf {e | ∃ G : Graph, G.V.card = N ∧ ∃ g : ℕ → Bool, e = G.ED p g}

namespace Graph
variable {G : Graph}

section chain
variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {θ : Bool} {s0 : ℕ} (hs0 : s0 ∈ G.V)
include hp0 hp1

lemma dist_nonneg (t x : ℕ) : 0 ≤ G.dist p θ s0 t x := by
  induction t generalizing x with
  | zero => simp only [dist]; split_ifs <;> norm_num
  | succ t ih =>
    simp only [dist]
    exact sum_nonneg fun y _ => sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (ih y) (Pin_pos hp0 hp1 θ c).le
      · exact le_rfl

include hs0

lemma dist_out (t : ℕ) {x : ℕ} (hx : x ∉ G.V) : G.dist p θ s0 t x = 0 := by
  cases t with
  | zero =>
    simp only [dist]
    rw [if_neg]
    rintro rfl
    exact hx hs0
  | succ t =>
    simp only [dist]
    apply sum_eq_zero
    intro y hy
    apply sum_eq_zero
    intro c _
    rw [if_neg]
    intro e
    exact hx (e ▸ lbl_mem hy)

lemma dist_sum (t : ℕ) : ∑ x ∈ G.V, G.dist p θ s0 t x = 1 := by
  classical
  induction t with
  | zero => simp only [dist]; rw [sum_ite_eq' G.V s0 (fun _ => (1:ℝ)), if_pos hs0]
  | succ t ih =>
    simp only [dist]
    rw [sum_comm]
    rw [← ih]
    apply sum_congr rfl
    intro y hy
    rw [sum_comm]
    have : ∀ c : Bool, ∑ x ∈ G.V, (if G.lbl c y = x then G.dist p θ s0 t y * Pin p θ c else 0) =
        G.dist p θ s0 t y * Pin p θ c := fun c => by
      rw [sum_ite_eq, if_pos (lbl_mem hy)]
    rw [sum_congr rfl (fun c _ => this c), ← mul_sum, Pin_sum, mul_one]

lemma dist_le_one (t x : ℕ) : G.dist p θ s0 t x ≤ 1 := by
  by_cases hx : x ∈ G.V
  · rw [← dist_sum hp0 hp1 hs0 t]
    exact single_le_sum (fun y _ => dist_nonneg hp0 hp1 t y) hx
  · rw [dist_out hp0 hp1 hs0 t hx]; norm_num

end chain

/-- Cesàro average of the laws at times `1..T`. -/
def mu (G : Graph) (p : ℝ) (θ : Bool) (s0 T x : ℕ) : ℝ :=
  (∑ t ∈ range T, G.dist p θ s0 (t+1) x) / T

section cesaro
variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {θ : Bool} {s0 : ℕ} (hs0 : s0 ∈ G.V)
include hp0 hp1

lemma mu_nonneg (T x : ℕ) : 0 ≤ G.mu p θ s0 T x :=
  div_nonneg (sum_nonneg fun t _ => dist_nonneg hp0 hp1 _ _) (Nat.cast_nonneg _)

include hs0

lemma mu_sum {T : ℕ} (hT : 0 < T) : ∑ x ∈ G.V, G.mu p θ s0 T x = 1 := by
  unfold mu
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  simp only [dist_sum hp0 hp1 hs0, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact mul_inv_cancel₀ (by exact_mod_cast hT.ne')

lemma mu_le_one (T x : ℕ) : G.mu p θ s0 T x ≤ 1 := by
  rcases Nat.eq_zero_or_pos T with h | h
  · simp [mu, h]
  by_cases hx : x ∈ G.V
  · rw [← mu_sum hp0 hp1 hs0 h]
    exact single_le_sum (fun y _ => mu_nonneg hp0 hp1 T y) hx
  · simp [mu, dist_out hp0 hp1 hs0 _ hx]

lemma errT_eq (g : ℕ → Bool) (T : ℕ) :
    G.errT p g θ s0 T = ∑ x ∈ G.V, if g x = θ then 0 else G.mu p θ s0 T x := by
  unfold errT wrong mu
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  split_ifs
  · simp
  · rw [div_eq_mul_inv]

lemma errT_bounds (g : ℕ → Bool) (T : ℕ) : 0 ≤ G.errT p g θ s0 T ∧ G.errT p g θ s0 T ≤ 1 := by
  rw [errT_eq hp0 hp1 hs0]
  constructor
  · exact sum_nonneg fun x _ => by split_ifs; exact le_rfl; exact mu_nonneg hp0 hp1 T x
  · rcases Nat.eq_zero_or_pos T with h | h
    · simp [mu, h]
    calc ∑ x ∈ G.V, (if g x = θ then 0 else G.mu p θ s0 T x) ≤ ∑ x ∈ G.V, G.mu p θ s0 T x :=
          sum_le_sum fun x _ => by split_ifs; exact mu_nonneg hp0 hp1 T x; exact le_rfl
      _ = 1 := mu_sum hp0 hp1 hs0 h

/-- The Cesàro averages are stationary up to `O(1/T)`. -/
lemma mu_defect (T : ℕ) (x : ℕ) :
    ∑ y ∈ G.V, ∑ c : Bool, (if G.lbl c y = x then G.mu p θ s0 T y * Pin p θ c else 0) -
      G.mu p θ s0 T x = (G.dist p θ s0 (T+1) x - G.dist p θ s0 1 x) / T := by
  have hL : ∑ y ∈ G.V, ∑ c : Bool, (if G.lbl c y = x then G.mu p θ s0 T y * Pin p θ c else 0) =
      (∑ t ∈ range T, G.dist p θ s0 (t+2) x) / T := by
    have e : ∀ y c, (if G.lbl c y = x then G.mu p θ s0 T y * Pin p θ c else 0) =
        (∑ t ∈ range T, (if G.lbl c y = x then G.dist p θ s0 (t+1) y * Pin p θ c else 0)) *
          (T:ℝ)⁻¹ := by
      intro y c
      unfold mu
      split_ifs
      · rw [← sum_mul, div_eq_mul_inv]; ring
      · simp
    simp_rw [e, ← sum_mul]
    rw [div_eq_mul_inv]
    congr 1
    have hc : ∀ y, ∑ c : Bool, ∑ t ∈ range T,
        (if G.lbl c y = x then G.dist p θ s0 (t+1) y * Pin p θ c else 0) =
        ∑ t ∈ range T, ∑ c : Bool,
        (if G.lbl c y = x then G.dist p θ s0 (t+1) y * Pin p θ c else 0) := fun y => sum_comm
    rw [sum_congr rfl (fun y _ => hc y), sum_comm]
    rfl
  rw [hL]
  unfold mu
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  have := sum_range_sub (fun i => G.dist p θ s0 (i+1) x) T
  simpa using this

end cesaro

/-! ### Uniqueness of the stationary law -/

lemma conn_back {Q : Finset ℕ} (hQ : ∀ y ∈ G.V, ∀ c, G.lbl c y ∈ Q → y ∈ Q) {y x0 : ℕ}
    (h : G.Conn y x0) (hy : y ∈ G.V) (hx0 : x0 ∈ Q) : y ∈ Q := by
  obtain ⟨n, x, h0, hn, hw⟩ := h
  have xmem := walk_mem hw (by rw [h0]; exact hy)
  have key : ∀ i ≤ n, x (n - i) ∈ Q := by
    intro i
    induction i with
    | zero => intro _; simpa [hn] using hx0
    | succ i ih =>
      intro hi
      have hj : n - (i+1) + 1 = n - i := by omega
      have hnext := ih (by omega)
      rw [← hj] at hnext
      rcases hw (n - (i+1)) (by omega) with e | e
      · refine hQ _ (xmem _ (by omega)) false ?_
        simp only [lbl, Bool.false_eq_true, if_false]
        rw [← e]
        exact hnext
      · refine hQ _ (xmem _ (by omega)) true ?_
        simp only [lbl, if_true]
        rw [← e]
        exact hnext
  have := key n le_rfl
  rwa [Nat.sub_self, h0] at this

/-- An irreducible chain has one stationary law. -/
lemma stat_unique (hirr : G.Irred) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {ν π : ℕ → ℝ}
    (hν : ∀ x ∈ G.V, 0 ≤ ν x) (hπ : ∀ x ∈ G.V, 0 < π x)
    (sν : ∑ x ∈ G.V, ν x = 1) (sπ : ∑ x ∈ G.V, π x = 1)
    (stν : G.Stat α β ν) (stπ : G.Stat α β π) : ∀ x ∈ G.V, ν x = π x := by
  classical
  obtain ⟨x0, hx0, hmax⟩ := exists_max_image G.V (fun x => ν x / π x) hirr.1
  set r := ν x0 / π x0
  have hle : ∀ y ∈ G.V, ν y ≤ r * π y := fun y hy => by
    have := hmax y hy
    simp only at this
    rwa [div_le_iff₀ (hπ y hy)] at this
  have hpc : ∀ c, 0 < pc α β c := fun c => by cases c <;> simp [pc, hα, hβ]
  set M := G.V.filter (fun y => ν y = r * π y)
  have pred : ∀ y ∈ G.V, ∀ c, G.lbl c y ∈ M → y ∈ M := by
    intro y hy c hm
    obtain ⟨hxV, hxe⟩ := mem_filter.mp hm
    have term : ∀ z ∈ G.V, ∀ c' ∈ (univ : Finset Bool),
        (if G.lbl c' z = G.lbl c y then ν z * pc α β c' else 0) ≤
          (if G.lbl c' z = G.lbl c y then r * π z * pc α β c' else 0) := by
      intro z hz c' _
      split_ifs
      · exact mul_le_mul_of_nonneg_right (hle z hz) (hpc c').le
      · exact le_rfl
    have heq : ∑ z ∈ G.V, ∑ c' : Bool,
        (if G.lbl c' z = G.lbl c y then ν z * pc α β c' else 0) =
        ∑ z ∈ G.V, ∑ c' : Bool,
        (if G.lbl c' z = G.lbl c y then r * π z * pc α β c' else 0) := by
      rw [stν _ hxV, hxe, ← stπ _ hxV, mul_sum]
      apply sum_congr rfl
      intro z _
      rw [mul_sum]
      apply sum_congr rfl
      intro c' _
      split_ifs <;> ring
    have outer := (sum_eq_sum_iff_of_le (fun z hz => sum_le_sum (term z hz))).mp heq y hy
    have inner := (sum_eq_sum_iff_of_le (term y hy)).mp outer c (mem_univ _)
    rw [if_pos rfl, if_pos rfl] at inner
    exact mem_filter.mpr ⟨hy, mul_right_cancel₀ (hpc c).ne' inner⟩
  have hx0M : x0 ∈ M := mem_filter.mpr ⟨hx0, by rw [div_mul_cancel₀ _ (hπ x0 hx0).ne']⟩
  have allM : ∀ y ∈ G.V, ν y = r * π y := fun y hy =>
    (mem_filter.mp (conn_back pred (hirr.2 y hy x0 hx0) hy hx0M)).2
  have hr : r = 1 := by
    have : ∑ x ∈ G.V, ν x = r * ∑ x ∈ G.V, π x := by rw [mul_sum]; exact sum_congr rfl allM
    rw [sν, sπ, mul_one] at this
    exact this.symm
  intro x hx
  rw [allM x hx, hr, one_mul]

lemma norm_pos (hirr : G.Irred) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℕ} (hx : x ∈ G.V) :
    0 < G.tw α β x / ∑ y ∈ G.V, G.tw α β y :=
  div_pos (tw_pos hα hβ (tree_exists hx (fun u hu => hirr.2 u hu x hx)))
    (sum_pos (fun y hy => tw_pos hα hβ (tree_exists hy (fun u hu => hirr.2 u hu y hy))) hirr.1)

lemma norm_sum (hirr : G.Irred) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∑ x ∈ G.V, G.tw α β x / ∑ y ∈ G.V, G.tw α β y = 1 := by
  have hZ : 0 < ∑ y ∈ G.V, G.tw α β y :=
    sum_pos (fun y hy => tw_pos hα hβ (tree_exists hy (fun u hu => hirr.2 u hu y hy))) hirr.1
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_inv_cancel₀ hZ.ne'

lemma Pe_pos (hirr : G.Irred) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < G.Pe p := by
  have hq : 0 < 1 - p := by linarith
  unfold Pe
  apply mul_pos (by norm_num)
  exact sum_pos (fun x hx => lt_min (norm_pos hirr hq hp0 hx) (norm_pos hirr hp0 hq hx)) hirr.1

/-! ### The long-run error is at least the stationary Bayes error -/

theorem ed_ge_pe (hirr : G.Irred) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (g : ℕ → Bool)
    {s0 : ℕ} (hs0 : s0 ∈ G.V) : ∃ θ, G.Pe p ≤ G.errLim p g θ s0 := by
  classical
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  -- a convergent subsequence of the Cesàro averages, for both truths at once
  let ι := Bool × {x // x ∈ G.V}
  let v : ℕ → ι → ℝ := fun T i => G.mu p i.1 s0 T i.2
  have hK : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hv : ∀ T, v T ∈ Set.pi Set.univ (fun _ : ι => Set.Icc (0:ℝ) 1) := fun T i _ =>
    ⟨mu_nonneg hp0 hp1 _ _, mu_le_one hp0 hp1 hs0 _ _⟩
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hv
  let nu : Bool → ℕ → ℝ := fun θ x => if hx : x ∈ G.V then ν (θ, ⟨x, hx⟩) else 0
  have hc : ∀ θ, ∀ x ∈ G.V, Tendsto (fun k => G.mu p θ s0 (φ k) x) atTop (𝓝 (nu θ x)) := by
    intro θ x hx
    simp only [nu, dif_pos hx]
    exact tendsto_pi_nhds.mp hlim (θ, ⟨x, hx⟩)
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have nu_nonneg : ∀ θ, ∀ x ∈ G.V, 0 ≤ nu θ x := fun θ x hx =>
    ge_of_tendsto' (hc θ x hx) (fun k => mu_nonneg hp0 hp1 _ _)
  have nu_sum : ∀ θ, ∑ x ∈ G.V, nu θ x = 1 := by
    intro θ
    have h1 := tendsto_finset_sum (f := fun x k => G.mu p θ s0 (φ k) x) G.V
      (fun x hx => hc θ x hx)
    have h2 : Tendsto (fun k => ∑ x ∈ G.V, G.mu p θ s0 (φ k) x) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (mu_sum hp0 hp1 hs0 (lt_of_lt_of_le zero_lt_one (le_trans hk (hφ.id_le k)))).symm
    exact tendsto_nhds_unique h1 h2
  have nu_stat : ∀ θ, ∀ x ∈ G.V, ∑ y ∈ G.V, ∑ c : Bool,
      (if G.lbl c y = x then nu θ y * Pin p θ c else 0) = nu θ x := by
    intro θ x hx
    have hL : Tendsto (fun k => ∑ y ∈ G.V, ∑ c : Bool,
        (if G.lbl c y = x then G.mu p θ s0 (φ k) y * Pin p θ c else 0) - G.mu p θ s0 (φ k) x)
        atTop (𝓝 (∑ y ∈ G.V, ∑ c : Bool,
          (if G.lbl c y = x then nu θ y * Pin p θ c else 0) - nu θ x)) := by
      apply Tendsto.sub _ (hc θ x hx)
      apply tendsto_finset_sum
      intro y hy
      apply tendsto_finset_sum
      intro c _
      split_ifs
      · exact (hc θ y hy).mul_const _
      · exact tendsto_const_nhds
    have e : (fun k => ∑ y ∈ G.V, ∑ c : Bool,
        (if G.lbl c y = x then G.mu p θ s0 (φ k) y * Pin p θ c else 0) - G.mu p θ s0 (φ k) x) =
        (fun k => (G.dist p θ s0 (φ k + 1) x - G.dist p θ s0 1 x) / (φ k : ℝ)) :=
      funext fun k => mu_defect hp0 hp1 hs0 (φ k) x
    have hb : Tendsto (fun T : ℕ => (G.dist p θ s0 (T+1) x - G.dist p θ s0 1 x) / (T : ℝ))
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_div_atTop_nhds_zero_nat (-2))
        (tendsto_const_div_atTop_nhds_zero_nat 2)
      · intro T
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
        linarith [dist_nonneg hp0 hp1 (θ := θ) (s0 := s0) (G := G) (T+1) x,
          dist_le_one hp0 hp1 hs0 (θ := θ) 1 x]
      · intro T
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
        linarith [dist_nonneg hp0 hp1 (θ := θ) (s0 := s0) (G := G) 1 x,
          dist_le_one hp0 hp1 hs0 (θ := θ) (T+1) x]
    rw [e] at hL
    have := tendsto_nhds_unique hL (hb.comp hφt)
    linarith
  -- the limits are the tree laws
  have id1 : ∀ x ∈ G.V, nu true x = G.pi1 p x :=
    stat_unique hirr hp0 hq (nu_nonneg true) (fun x hx => norm_pos hirr hp0 hq hx) (nu_sum true)
      (norm_sum hirr hp0 hq) (fun x hx => by have := nu_stat true x hx; rwa [Pin_true] at this)
      (stat_norm (by ring))
  have id0 : ∀ x ∈ G.V, nu false x = G.pi0 p x :=
    stat_unique hirr hq hp0 (nu_nonneg false) (fun x hx => norm_pos hirr hq hp0 hx)
      (nu_sum false) (norm_sum hirr hq hp0)
      (fun x hx => by have := nu_stat false x hx; rwa [Pin_false] at this) (stat_norm (by ring))
  -- the error along the subsequence
  have herr : ∀ θ, Tendsto (fun k => G.errT p g θ s0 (φ k)) atTop
      (𝓝 (∑ x ∈ G.V, if g x = θ then 0 else nu θ x)) := by
    intro θ
    simp_rw [errT_eq hp0 hp1 hs0]
    apply tendsto_finset_sum
    intro x hx
    split_ifs
    · exact tendsto_const_nhds
    · exact hc θ x hx
  have hsum := (herr false).add (herr true)
  have hge : 2 * G.Pe p ≤ (∑ x ∈ G.V, if g x = false then 0 else nu false x) +
      ∑ x ∈ G.V, if g x = true then 0 else nu true x := by
    unfold Pe
    rw [← sum_add_distrib]
    have : ∑ x ∈ G.V, min (G.pi0 p x) (G.pi1 p x) ≤ ∑ x ∈ G.V,
        ((if g x = false then 0 else nu false x) + if g x = true then 0 else nu true x) := by
      apply sum_le_sum
      intro x hx
      rw [id0 x hx, id1 x hx]
      cases g x <;> simp
    linarith
  by_contra hcon
  push_neg at hcon
  have hbd : ∀ θ, IsBoundedUnder (· ≤ ·) atTop (fun T => G.errT p g θ s0 T) := fun θ =>
    isBoundedUnder_of ⟨1, fun T => (errT_bounds hp0 hp1 hs0 g T).2⟩
  set c0 := (G.errLim p g false s0 + G.Pe p) / 2
  set c1 := (G.errLim p g true s0 + G.Pe p) / 2
  have ev0 := eventually_lt_of_limsup_lt (show G.errLim p g false s0 < c0 by
    have := hcon false; simp only [c0]; linarith) (hbd false)
  have ev1 := eventually_lt_of_limsup_lt (show G.errLim p g true s0 < c1 by
    have := hcon true; simp only [c1]; linarith) (hbd true)
  have hlt : c0 + c1 < (∑ x ∈ G.V, if g x = false then 0 else nu false x) +
      ∑ x ∈ G.V, if g x = true then 0 else nu true x := by
    have := hcon false
    have := hcon true
    simp only [c0, c1]
    linarith
  have evS := hsum.eventually (lt_mem_nhds hlt)
  obtain ⟨k, hk1, hk2⟩ := ((hφt.eventually (ev0.and ev1)).and evS).exists
  linarith [hk1.1, hk1.2]

/-! ### Closed classes -/

/-- The machine restricted to a closed set of states. -/
def restrict (G : Graph) (U : Finset ℕ) (ha : ∀ u ∈ U, G.a u ∈ U) (hb : ∀ u ∈ U, G.b u ∈ U) :
    Graph := ⟨U, G.a, G.b, ha, hb⟩

lemma conn_refl (u : ℕ) : G.Conn u u :=
  ⟨0, fun _ => u, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

lemma conn_trans {u v w : ℕ} (h1 : G.Conn u v) (h2 : G.Conn v w) : G.Conn u w := by
  obtain ⟨n, x, hx0, hxn, hx⟩ := h1
  obtain ⟨m, y, hy0, hym, hy⟩ := h2
  refine ⟨n + m, fun i => if i ≤ n then x i else y (i - n), by simp [hx0], ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      simp only [Nat.add_zero, le_refl, if_true]
      rw [hxn, ← hy0, hym]
    · simp only
      rw [if_neg (by omega), show n + m - n = m by omega, hym]
  · intro i hi
    simp only
    by_cases h1 : i + 1 ≤ n
    · rw [if_pos h1, if_pos (by omega)]
      exact hx i (by omega)
    · by_cases h2 : i ≤ n
      · have hin : i = n := by omega
        rw [if_neg h1, if_pos h2, show i + 1 - n = 0 + 1 by omega, hin, hxn, ← hy0]
        exact hy 0 (by omega)
      · rw [if_neg h1, if_neg h2, show i + 1 - n = (i - n) + 1 by omega]
        exact hy (i - n) (by omega)

lemma conn_lbl {u v : ℕ} (h : G.Conn u v) (c : Bool) : G.Conn u (G.lbl c v) := by
  refine conn_trans h ⟨1, fun i => if i = 0 then v else G.lbl c v, by simp, by simp, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  cases c <;> simp [lbl]

/-- Every machine has a closed class on which it is irreducible. -/
lemma closed_class (hne : G.V.Nonempty) : ∃ U ⊆ G.V, ∃ (ha : ∀ u ∈ U, G.a u ∈ U)
    (hb : ∀ u ∈ U, G.b u ∈ U), (G.restrict U ha hb).Irred := by
  classical
  let R : ℕ → Finset ℕ := fun u => G.V.filter (fun v => G.Conn u v)
  obtain ⟨u, hu, hmin⟩ := exists_min_image G.V (fun u => (R u).card) hne
  have closed : ∀ c, ∀ v ∈ R u, G.lbl c v ∈ R u := by
    intro c v hv
    obtain ⟨hvV, hc⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨lbl_mem hvV, conn_lbl hc c⟩
  refine ⟨R u, filter_subset _ _, fun v hv => closed false v hv, fun v hv => closed true v hv,
    ⟨u, mem_filter.mpr ⟨hu, conn_refl u⟩⟩, ?_⟩
  intro v hv v' hv'
  obtain ⟨hvV, huv⟩ := mem_filter.mp hv
  have hsub : R v ⊆ R u := fun w hw => by
    obtain ⟨hwV, hvw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwV, conn_trans huv hvw⟩
  have heq : R v = R u := eq_of_subset_of_card_le hsub (hmin v hvV)
  have : v' ∈ R v := by rw [heq]; exact hv'
  exact (mem_filter.mp this).2

section restrict
variable {U : Finset ℕ} {ha : ∀ u ∈ U, G.a u ∈ U} {hb : ∀ u ∈ U, G.b u ∈ U}
  {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {θ : Bool} {s0 : ℕ} (hs0 : s0 ∈ U) (hU : U ⊆ G.V)
include hp0 hp1 hs0 hU

lemma restrict_dist (t x : ℕ) : G.dist p θ s0 t x = (G.restrict U ha hb).dist p θ s0 t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [dist]
    rw [← sum_subset hU]
    · apply sum_congr rfl
      intro y _
      simp only [ih]
      rfl
    · intro y _ hy
      apply sum_eq_zero
      intro c _
      rw [ih, dist_out (G := G.restrict U ha hb) hp0 hp1 hs0 t hy]
      simp

lemma restrict_errLim (g : ℕ → Bool) :
    G.errLim p g θ s0 = (G.restrict U ha hb).errLim p g θ s0 := by
  have hw : ∀ t, G.wrong p g θ s0 t = (G.restrict U ha hb).wrong p g θ s0 t := by
    intro t
    unfold wrong
    rw [← sum_subset hU]
    · apply sum_congr rfl
      intro x _
      rw [restrict_dist hp0 hp1 hs0 hU]
    · intro x _ hx
      rw [restrict_dist hp0 hp1 hs0 hU, dist_out (G := G.restrict U ha hb) hp0 hp1 hs0 t hx]
      simp
  unfold errLim errT
  simp only [hw]

end restrict

/-! ### The theorem -/

/-- The finite-`N` bound of Theorem `thm:Esecond`: `δ C/(C+δ)(N-1) + 2 ln(2N) + δ`,
    `C = C* + δ`. -/
def bnd (p : ℝ) (N : ℕ) : ℝ :=
  log (p/(1-p)) * (C + log (p/(1-p))) / ((C + log (p/(1-p))) + log (p/(1-p))) * ((N:ℝ) - 1) +
    2 * log (2 * N) + log (p/(1-p))

lemma bnd_mono {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N M : ℕ} (h1 : 1 ≤ N) (h : N ≤ M) :
    bnd p N ≤ bnd p M := by
  have hq : 0 < 1 - p := by linarith
  have hδ : 0 < log (p/(1-p)) := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have hk : 0 ≤ log (p/(1-p)) * (C + log (p/(1-p))) / ((C + log (p/(1-p))) + log (p/(1-p))) :=
    div_nonneg (mul_nonneg hδ.le (by linarith [Cpos])) (by linarith [Cpos])
  have hNM : (N:ℝ) ≤ M := by exact_mod_cast h
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hl : log (2 * (N:ℝ)) ≤ log (2 * M) := log_le_log (by linarith) (by linarith)
  unfold bnd
  nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ) - 1 ≤ M - 1 by linarith) hk]

lemma errLim_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {g : ℕ → Bool} {θ : Bool} {s0 : ℕ}
    (hs0 : s0 ∈ G.V) : G.errLim p g θ s0 ≤ 1 := by
  apply limsup_le_of_le
  · exact (isBoundedUnder_of ⟨0, fun T => (errT_bounds hp0 hp1 hs0 g T).1⟩).isCoboundedUnder_le
  · exact Eventually.of_forall fun T => (errT_bounds hp0 hp1 hs0 g T).2

lemma ED_bdd (p : ℝ) (g : ℕ → Bool) :
    BddAbove {e | ∃ θ : Bool, ∃ s0 ∈ G.V, e = G.errLim p g θ s0} := by
  classical
  have : {e | ∃ θ : Bool, ∃ s0 ∈ G.V, e = G.errLim p g θ s0} ⊆
      ↑((univ ×ˢ G.V).image (fun q : Bool × ℕ => G.errLim p g q.1 q.2)) := by
    rintro e ⟨θ, s0, hs0, rfl⟩
    exact mem_coe.mpr (mem_image.mpr ⟨(θ, s0), mem_product.mpr ⟨mem_univ _, hs0⟩, rfl⟩)
  exact (Finset.bddAbove _).mono this

lemma ED_le_one (hne : G.V.Nonempty) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (g : ℕ → Bool) :
    G.ED p g ≤ 1 := by
  obtain ⟨s0, hs0⟩ := hne
  unfold ED
  have hne' : Set.Nonempty {e | ∃ θ : Bool, ∃ s0 ∈ G.V, e = G.errLim p g θ s0} :=
    ⟨G.errLim p g true s0, true, s0, hs0, rfl⟩
  refine csSup_le hne' ?_
  rintro e ⟨θ, s1, hs1, rfl⟩
  exact errLim_le_one hp0 hp1 hs1

/-- Every machine with `N` states has `E_D ≥ e^{-bnd N}`. -/
theorem ED_ge (hne : G.V.Nonempty) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) (g : ℕ → Bool) :
    exp (-bnd p G.V.card) ≤ G.ED p g := by
  have hp0 : 0 < p := by linarith
  obtain ⟨U, hU, ha, hb, hirr⟩ := closed_class hne
  obtain ⟨s0, hs0⟩ := hirr.1
  obtain ⟨θ, hθ⟩ := ed_ge_pe hirr hp hp1 g hs0
  have hsb := stationary_bound hirr hp hp1
  have hPe0 := Pe_pos hirr hp0 hp1
  have e1 : exp (-bnd p U.card) ≤ (G.restrict U ha hb).Pe p := by
    rw [← exp_log hPe0]
    apply exp_le_exp.mpr
    unfold bnd
    exact neg_le.mp hsb
  have e2 : bnd p U.card ≤ bnd p G.V.card := bnd_mono hp hp1 (card_pos.mpr hirr.1) (card_le_card hU)
  have e3 : (G.restrict U ha hb).errLim p g θ s0 = G.errLim p g θ s0 :=
    (restrict_errLim hp0 hp1 hs0 hU g).symm
  have e4 : G.errLim p g θ s0 ≤ G.ED p g := le_csSup (ED_bdd p g) ⟨θ, s0, hU hs0, rfl⟩
  calc exp (-bnd p G.V.card) ≤ exp (-bnd p U.card) := exp_le_exp.mpr (by linarith)
    _ ≤ (G.restrict U ha hb).Pe p := e1
    _ ≤ (G.restrict U ha hb).errLim p g θ s0 := hθ
    _ = G.errLim p g θ s0 := e3
    _ ≤ G.ED p g := e4

end Graph

open Graph in
lemma OPT_ge {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    exp (-bnd p N) ≤ OPT p N := by
  apply le_csInf
  · refine ⟨_, ⟨range N, fun _ => 0, fun _ => 0, fun _ _ => mem_range.mpr (show 0 < N by omega),
      fun _ _ => mem_range.mpr (show 0 < N by omega)⟩, card_range N, fun _ => true, rfl⟩
  · rintro e ⟨G, hG, g, rfl⟩
    have hne : G.V.Nonempty := card_pos.mp (by omega)
    have := ED_ge hne hp hp1 g
    rwa [hG] at this

open Graph in
lemma OPT_le_one {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) : OPT p N ≤ 1 := by
  have hp0 : 0 < p := by linarith
  let G0 : Graph := ⟨range N, fun _ => 0, fun _ => 0, fun _ _ => mem_range.mpr (show 0 < N by omega),
      fun _ _ => mem_range.mpr (show 0 < N by omega)⟩
  have hne : G0.V.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  calc OPT p N ≤ G0.ED p (fun _ => true) := by
        apply csInf_le
        · refine ⟨exp (-bnd p N), ?_⟩
          rintro e ⟨G, hG, g, rfl⟩
          have := ED_ge (card_pos.mp (by omega) : G.V.Nonempty) hp hp1 g
          rwa [hG] at this
        · exact ⟨G0, card_range N, fun _ => true, rfl⟩
    _ ≤ 1 := ED_le_one hne hp0 hp1 _

/-- **`-ln OPT_N ≤ δ C/(C+δ)(N-1) + 2 ln(2N) + δ`** for every `N ≥ 1`. -/
theorem neg_log_OPT {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    -log (OPT p N) ≤ Graph.bnd p N := by
  have h := OPT_ge hp hp1 hN
  have := log_le_log (exp_pos _) h
  rw [log_exp] at this
  linarith

lemma bnd_div_le {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    Graph.bnd p N / N ≤ log (p/(1-p)) - log (p/(1-p)) ^ 2 / (C + 2 * log (p/(1-p))) +
      (2 * log (2 * N) + log (p/(1-p))) / N := by
  have hq : 0 < 1 - p := by linarith
  set δ := log (p/(1-p))
  have hδ : 0 < δ := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hC : 0 < C + 2 * δ := by linarith [Cpos]
  have ek : δ * (C + δ) / ((C + δ) + δ) = δ - δ ^ 2 / (C + 2 * δ) := by
    have hC' : C + 2 * δ ≠ 0 := hC.ne'
    rw [show C + δ + δ = C + 2 * δ by ring]
    field_simp
    ring
  have hk : 0 ≤ δ - δ ^ 2 / (C + 2 * δ) := by
    rw [← ek]; exact div_nonneg (mul_nonneg hδ.le (by linarith [Cpos])) (by linarith [Cpos])
  unfold Graph.bnd
  rw [ek, add_assoc, add_div, mul_div_assoc]
  have : ((N:ℝ) - 1) / N ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have := mul_le_mul_of_nonneg_left this hk
  linarith

/-- **Theorem `thm:Esecond`** (upper bound): for every `ε > 0`, eventually
    `-(1/N) ln OPT_N ≤ δ - δ²/(C* + 2δ) + ε`. -/
theorem Edet_eventually {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, -log (OPT p N) / N ≤
      log (p/(1-p)) - log (p/(1-p)) ^ 2 / (C + 2 * log (p/(1-p))) + ε := by
  have hq : 0 < 1 - p := by linarith
  set δ := log (p/(1-p))
  have hδ : 0 < δ := log_pos (by rw [lt_div_iff₀ hq]; linarith)
  have hlog := (isLittleO_log_id_atTop.bound (show 0 < ε / 8 by linarith))
  have h2N : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [h2N.eventually hlog, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * δ / ε)] with N hl hN1 hNδ
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0:ℝ) < N := by linarith
  simp only [Real.norm_eq_abs, id] at hl
  have hl' : log (2 * N) ≤ ε / 8 * (2 * N) := by
    calc log (2 * (N:ℝ)) ≤ |log (2 * N)| := le_abs_self _
      _ ≤ ε / 8 * |2 * (N:ℝ)| := hl
      _ = ε / 8 * (2 * N) := by rw [abs_of_pos (by linarith)]
  have hδN : δ ≤ ε / 2 * N := by
    have := (div_le_iff₀ hε).mp hNδ
    linarith
  have rest : (2 * log (2 * N) + δ) / N ≤ ε := by
    rw [div_le_iff₀ hN0]; nlinarith
  have := bnd_div_le hp hp1 hN1
  have hb := div_le_div_of_nonneg_right (neg_log_OPT hp hp1 hN1) hN0.le
  linarith

/-- **Theorem `thm:Esecond`**: `E_det(p) = liminf_N -(1/N) ln OPT_N ≤ δ - δ²/(C* + 2δ)`,
    where `C* = 1/η = √5 φ ln φ` and `δ = ln(p/q)`. -/
theorem Edet_le {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    liminf (fun N : ℕ => -log (OPT p N) / N) atTop ≤
      log (p/(1-p)) - log (p/(1-p)) ^ 2 / (C + 2 * log (p/(1-p))) := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => -log (OPT p N) / N) := by
    refine isBoundedUnder_of ⟨0, fun N => ?_⟩
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have hpos : 0 < OPT p N := lt_of_lt_of_le (exp_pos _) (OPT_ge hp hp1 h)
      have := log_nonpos hpos.le (OPT_le_one hp hp1 h)
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  exact liminf_le_of_frequently_le (Edet_eventually hp hp1 hε).frequently hbdd

end SharpT
