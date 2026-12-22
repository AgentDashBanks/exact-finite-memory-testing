import Frontier.Gain
noncomputable section
namespace SharpT.Frontier
open Real Finset
def Pack (x : ℝ) (n : ℕ) (a b c : ℝ) := ∃ s : Word, Lad s ∧ Live s n ∧
  gain s x n=exp a ∧ gain s x⁻¹ n=exp b ∧
  ∀ i ≤ n, exp b ≤ c*gain s x⁻¹ i
def Has (x : ℝ) (n : ℕ) (a b : ℝ) := ∃ c, 1 ≤ c ∧ Pack x n a b c
variable {s : Word} {n m : ℕ} {x a b d e c : ℝ}
lemma pack_of (xp : 0 < x) (hs : Lad s) (live : Live s n) :
    Has x n (log (gain s x n)) (log (gain s x⁻¹ n)) := by
  let g := gain s x⁻¹
  have pos (i : ℕ) (hi : i ≤ n) : 0 < g i := gain_pos (inv_pos.mpr xp) (live_le live hi)
  obtain ⟨i,hi,r⟩ := exists_min_image (range (n+1)) g (nonempty_range_iff.mpr (by omega))
  have p := pos i (by have := mem_range.mp hi; omega)
  refine ⟨g n/g i,(one_le_div p).mpr (r _ (mem_range.mpr (by omega))),s,hs,live,
    (exp_log (gain_pos xp live)).symm,(exp_log (pos n le_rfl)).symm,?_⟩
  intro j hj
  rw [exp_log (pos n le_rfl)]
  change g n ≤ g n/g i*g j
  have q := pos n le_rfl
  calc
    _ = g n/g i*g i := (div_mul_cancel₀ _ p.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (r _ (mem_range.mpr (by omega))) (by positivity)

lemma pack_nil (hc : 1 ≤ c) : Pack x 0 0 0 c := by
  refine ⟨id,fun _ => le_rfl,fun i h l => by omega,by simp,by simp,?_⟩
  intro i hi; simp [show i=0 by omega,hc]

lemma join (xp : 0 < x) (l : Pack x n a b c) {k h : ℝ} (r : Pack x m d e k)
    (left : c*exp e ≤ h) (right : k ≤ h) : Pack x (n+m) (a+d) (b+e) h := by
  obtain ⟨s,hs,ls,sa,sb,sc⟩ := l
  obtain ⟨t,ht,lt,td,te,tk⟩ := r
  let w := fun i => if i ≤ n then s i else t (i-n)
  have hw : Lad w := by
    intro i
    unfold w
    split
    · exact hs i
    · exact (ht _).trans (Nat.sub_le _ _)
  have lw : Live w (n+m) := by
    intro i hi hj
    unfold w
    split
    · exact ls _ hi (by omega)
    · exact lt _ (by omega) (by omega)
  have first (v : ℝ) (vp : 0 < v) (i : ℕ) (hi : i ≤ n) : gain w v i=gain s v i := by
    simpa only [zero_add,gain0,one_mul] using gain_shift (m:=0) (n:=i) vp hs hw
      (fun j _ hj => by simp [w,hj.trans hi])
  have last (v : ℝ) (vp : 0 < v) (j : ℕ) : gain w v (n+j)=gain s v n*gain t v j := by
    rw [gain_shift (s:=t) vp ht hw (fun i hi _ => by simp [w,hi.ne',Nat.not_le.mpr hi]),
      first v vp n le_rfl]
  have z := inv_pos.mpr xp
  refine ⟨w,hw,lw,by rw [last x xp,sa,td,exp_add],by rw [last _ z,sb,te,exp_add],?_⟩
  intro i hi
  rw [exp_add]
  rcases le_or_gt i n with h1|h1
  · rw [first _ z i h1]
    apply (mul_le_mul_of_nonneg_right (sc i h1) (exp_pos e).le).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right left (gain_pos z (live_le ls h1)).le
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h1.le
    rw [last _ z,sb,mul_left_comm h]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hj : j ≤ m := by omega
    exact (tk j hj).trans (mul_le_mul_of_nonneg_right right (gain_pos z (live_le lt hj)).le)

lemma times_pack (xp : 0 < x) (hc : 1 ≤ c) (l : Pack x n a b c) (hb : b ≤ 0) (k : ℕ) :
    Pack x (k*n) (k*a) (k*b) c := by
  induction k with
  | zero => simpa using (pack_nil (x:=x) hc)
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact join xp ih l (mul_le_of_le_one_right (zero_le_one.trans hc) (exp_le_one_iff.mpr hb)) le_rfl

lemma append_has (xp : 0 < x) (l : Has x n a b) (r : Has x m d e) :
    Has x (n+m) (a+d) (b+e) := by
  obtain ⟨c,hc,u⟩ := l
  obtain ⟨k,hk,v⟩ := r
  exact ⟨max (c*exp e) k,hk.trans (le_max_right _ _),join xp u v (le_max_left _ _) (le_max_right _ _)⟩
lemma times_has (xp : 0 < x) (l : Has x n a b) (k : ℕ) : Has x (k*n) (k*a) (k*b) := by
  induction k with
  | zero => simpa using (show Has x 0 0 0 from ⟨1,le_rfl,pack_nil le_rfl⟩)
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact append_has xp ih l
end SharpT.Frontier
