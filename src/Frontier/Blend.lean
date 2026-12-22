import Frontier.Cloud
noncomputable section
namespace SharpT.Frontier
open Real Finset Grade Filter Topology
variable {x p r : ℝ} {m : ℕ} {y w : Point}
lemma realizable (xp : 0 < x) (h : y ∈ cloud x m) :
    ∃ n : ℕ, 0 < n ∧ Has x n (n*y.2) (n*y.1) := by
  obtain ⟨n,hn,_,s,hs,live,rfl⟩ := h
  have np : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨n,hn,?_⟩
  simp only [blockPoint,mul_div_cancel₀ _ np.ne']
  exact pack_of xp hs live

lemma blend (xp : 0 < x) (hy : y ∈ cloud x m) (hw : w ∈ cloud x m)
    (lo : y.1 < 0) (hi : 0 < w.1) (lt : r < cross y w) :
    ∃ n : ℕ, ∃ a b, 0 < n ∧ Has x n a b ∧ b ≤ 0 ∧ n*r ≤ a := by
  obtain ⟨i,ip,u⟩ := realizable xp hy
  obtain ⟨j,jp,v⟩ := realizable xp hw
  have i0 : (0:ℝ) < i := by exact_mod_cast ip
  have j0 : (0:ℝ) < j := by exact_mod_cast jp
  let t := (i:ℝ)*(-y.1)/(j*w.1)
  have tp : 0 < t := div_pos (mul_pos i0 (neg_pos.mpr lo)) (mul_pos j0 hi)
  have eq : t*(j*w.1) = i*(-y.1) := div_mul_cancel₀ _ (by positivity)
  let a := (i:ℝ)*(y.2-r)
  let b := (j:ℝ)*(w.2-r)
  have g : 0 < a+t*b := by
    apply pos_of_mul_pos_left _ hi.le
    unfold cross at lt
    rw [lt_div_iff₀ (by linarith : 0 < w.1-y.1)] at lt
    unfold a b
    linarith only [mul_lt_mul_of_pos_left lt i0,congrArg (· * (w.2-r)) eq]
  obtain ⟨k,hk⟩ := exists_nat_gt (|b|/(a+t*b))
  have k0 : 0 < k := by exact_mod_cast (div_nonneg (abs_nonneg b) g.le).trans_lt hk
  rw [div_lt_iff₀ g] at hk
  let l := ⌊(k:ℝ)*t⌋₊
  have h1 : (l:ℝ) ≤ k*t := Nat.floor_le (by positivity)
  have h2 : (k:ℝ)*t < l+1 := Nat.lt_floor_add_one _
  have er : ((k:ℝ)*t-l)*b ≤ |b| := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (sub_nonneg.mpr h1)).trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  refine ⟨_,_,_,Nat.add_pos_left (Nat.mul_pos k0 ip) _,append_has xp (times_has xp u k)
    (times_has xp v l),?_,?_⟩
  · linarith only [congrArg ((k:ℝ)*·) eq,mul_le_mul_of_nonneg_right h1 (mul_pos j0 hi).le]
  · push_cast
    unfold a b at *
    linarith only [hk,er]

lemma best_ach (hp : 1/2 < p) (hp1 : p < 1) (e : x*(1-p)=p) (xl : 2 ≤ x)
    (hm : 0 < m) : Ach p (best x m) := by
  have xp : 0 < x := by linarith
  have h := greatest xl hm
  have pos := (log_pos (show 1 < x by linarith)).trans_le (h.2 (unit_score xl hm))
  intro ε he
  let r := best x m - min ε (best x m)
  have rp : 0 ≤ r := sub_nonneg.mpr (min_le_right _ _)
  have l : r < best x m := sub_lt_self _ (lt_min he pos)
  have u : Ach p r := by
    rcases h.1 with ⟨y,⟨hy,le⟩,eq⟩|⟨⟨y,w⟩,⟨⟨hy,hw⟩,lo,hi⟩,eq⟩
    · obtain ⟨n,hn,pkt⟩ := realizable xp hy
      exact pack_rate hp hp1 e xp pkt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) le)
        hn rp (mul_le_mul_of_nonneg_left (show r ≤ y.2 by change y.2=best x m at eq; linarith)
          (Nat.cast_nonneg _))
    · change cross y w=best x m at eq
      obtain ⟨_,_,_,hn,k,d,a⟩ := blend xp hy hw lo hi (l.trans_eq eq.symm)
      exact pack_rate hp hp1 e xp k d hn rp a
  filter_upwards [u (ε/2) (by linarith)] with N hN
  unfold r at hN
  linarith only [hN,min_le_left ε (best x m)]
end SharpT.Frontier
