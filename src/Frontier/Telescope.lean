import Frontier.Quarter
noncomputable section
namespace SharpT.Frontier.Nine
open Real Grade Filter Topology
variable {x v p : ℝ}

def loss (x : ℝ) (s : Word) (n : ℕ) :=
  log (Z s x⁻¹ n) - n*f x - chord x * (log (Z s x n)-n*g x)

lemma translate (hx : 0 < x) {s : Word} {n : ℕ} (h : Live s n) :
    loss x s n = log (gain s x n)-n*(log x+f x) -
      chord x * (log (gain s x⁻¹ n)-n*(g x-log x)) := by
  simp only [loss,gain,inv_inv,log_mul (pow_pos (inv_pos.mpr hx) n).ne' (Z_pos h hx.le).ne',
    log_mul (pow_pos hx n).ne' (Z_pos h (inv_pos.mpr hx).le).ne',log_pow,log_inv]
  ring

/-- Repeating a block amplifies its excess exactly, even for noninteger slopes. -/
lemma amplify (hx : 0 < x) {s : Word} {n : ℕ} (hs : Lad s) (h : Live s n) (k : ℕ) :
    ∃ t, Lad t ∧ Live t (k*n) ∧ loss x t (k*n) = k*loss x s n := by
  obtain ⟨_,_,t,ht,l,a,b,_⟩ := times_has hx (pack_of hx hs h) k
  refine ⟨t,ht,l,?_⟩
  rw [translate hx h,translate hx l,a,b,log_exp,log_exp,Nat.cast_mul]
  ring

theorem support_of_bounded (hx : 0 < x) {K : ℝ}
    (bound : ∀ (s : Word) (n : ℕ), Lad s → Live s n → loss x s n ≤ K) : Support x := by
  intro s n hs h _
  rw [← sub_nonpos]
  change loss x s n ≤ 0
  by_contra! pos
  obtain ⟨k,hk⟩ := exists_nat_gt (K/loss x s n)
  obtain ⟨t,ht,l,a⟩ := amplify hx hs h k
  have b := bound t (k*n) ht l
  rw [a] at b
  exact (not_lt_of_ge b) ((div_lt_iff₀ pos).mp hk)

/-- A bounded initial cost and an edge potential suffice. The two trajectory
functions encode the normalized log gain and the potential of the suffix. -/
def Witness (x : ℝ) := ∃ K : ℝ, ∀ (s : Word) (n : ℕ), Lad s → Live s n →
  ∃ A H : ℕ → ℝ, A 0 - H 0 ≤ K ∧ loss x s n ≤ A n - H n + K ∧
    ∀ i < n, A (i+1) - A i ≤ H (i+1) - H i

theorem from_edges (hx : 0 < x) (w : Witness x) : Support x := by
  obtain ⟨K,v⟩ := w
  apply support_of_bounded hx (K:=K+K)
  intro s n hs h
  obtain ⟨A,H,l,u,e⟩ := v s n hs h
  have t (i : ℕ) (hi : i ≤ n) : A i - H i ≤ K := by
    induction i with
    | zero => exact l
    | succ i ih => linarith only [ih (by omega),e i (by omega)]
  exact u.trans (add_le_add (t n le_rfl) le_rfl)

theorem from_edge_family {b : ℝ} (hb : 2 < b) (hi : b ≤ 3)
    (w : ∀ x : ℝ, 2 ≤ x → x ≤ b → Witness x) :
    (∀ p x : ℝ, 1/2 < p → p < 1 → x*(1-p)=p → 2 ≤ x → x ≤ b →
      exponent p = formula x) ∧ Tendsto (rise exponent) (𝓝[>] 0) (𝓝 slope9) := by
  have h (x : ℝ) (l : 2 ≤ x) (u : x ≤ b) := from_edges (by linarith : 0 < x) (w x l u)
  exact ⟨fun _ x hp h1 e l u => exact_of_support hp h1 e l (u.trans hi) (h x l u),
    right_of_support hb hi h⟩

end SharpT.Frontier.Nine
