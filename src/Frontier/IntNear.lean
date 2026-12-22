import Frontier.IntStrict
noncomputable section
namespace SharpT.Frontier.Integers
open Real Finset Filter Topology Grade Nine Nine.AnyWindow
set_option maxHeartbeats 1500000
variable {k m s i n t d : ℕ} {x b P B : ℝ}


variable {p q r a coef : ℝ}

lemma c_odd (ph : p<1) : DifferentiableAt ℝ odds p := by
  exact differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) (by linarith)

lemma d_center (hp : 0<p) (ph : p<1) (k : ℕ) (r : ℝ) :
    DifferentiableAt ℝ (fun u => center k u (1-u) r) p := by
  have e : 0<1-p := by linarith
  unfold center
  fun_prop (disch := positivity)

lemma c_row (ph : p<1) (op : 0<odds p) (k i : ℕ) :
    ContinuousAt (fun u => row k (odds u) i) p := by
  have c := ((c_odd ph).continuousAt.log op.ne')
  unfold row shift
  fun_prop (disch := exact op.ne')

lemma c_bill (ph : p<1) (op : 0<odds p) (m i : ℕ) :
    ContinuousAt (fun u => bill m P B (odds u) i) p := by
  unfold bill rate fees
  split_ifs
  all_goals first | exact continuousAt_const | exact (continuousAt_const.max (continuousAt_const.sub (c_row ph op (m+1) i))).neg

lemma many {F : ℝ → ℕ → Prop} (n : ℕ)
    (h : ∀ i : ℕ, 0 < i → i<n → ∀ᶠ u in 𝓝 p, F u i) :
    ∀ᶠ u in 𝓝 p, ∀ i : ℕ, 0 < i → i<n → F u i := by
  induction n with
  | zero => exact Eventually.of_forall fun u i hi l => by omega
  | succ n ih =>
    by_cases e : n=0
    · exact Eventually.of_forall fun u i hi l => by omega
    filter_upwards [ih (fun i hi l => h i hi (by omega)), h n (by omega) (by omega)] with u v w
    intro i hi l
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|a
    · exact v _ hi a
    rwa [a]

def touch (k : ℕ) (p r b : ℝ) :=
  ∀ᶠ u in 𝓝 p, exponent u ≤ base k r u + b/2 * shift k (odds u)

lemma nearby (hm : 4≤m) (hp : 1/2<p) (ph : p<1) (ho : odds p=(m:ℝ)+1)
    (hr : 0<r) (hl : r<1) (cl : ((m+1:ℕ):ℝ)*((1-r)/r)<1) (bp : 0<b)
    (short : ∀ i : ℕ, 0 < i → i<m+1 → center (m+1) p (1-p) r - p*(1-p)^i <
      b * bill m (prize m) (fee m) (m+1:ℝ) i)
    (long : center (m+1) p (1-p) r / factor (m+1) r < b*prize m) :
    touch (m+1) p r b := by
  have op : 0<odds p := by rw [ho];positivity
  have xl : 2<odds p := by rw [ho];linarith [show (4:ℝ)≤m by exact_mod_cast hm]
  have cont := (d_center (by linarith : 0<p) ph (m+1) r).continuousAt
  have o := (c_odd ph).continuousAt
  have s : ∀ᶠ u in 𝓝 p, ∀ i : ℕ, 0 < i → i<m+1 →
      center (m+1) u (1-u) r - u*(1-u)^i <
      b * bill m (prize m) (fee m) (odds u) i := by
    apply many
    intro i hi il
    have a : ContinuousAt (fun u : ℝ => u*(1-u)^i) p := by fun_prop
    exact (cont.sub a).eventually_lt (continuousAt_const.mul (c_bill ph op m i))
      (by simpa only [ho] using short i hi il)
  obtain ⟨z,w⟩ := terms hm
  rw [←ho] at z w
  filter_upwards [s,lt_mem_nhds hp,gt_mem_nhds ph,o.eventually (lt_mem_nhds xl),
    (c_row ph op (m+1) m).neg.eventually (gt_mem_nhds z),
    (c_row ph op (m+1) (m+2)).eventually (lt_mem_nhds w),
    (cont.div_const (factor (m+1) r)).eventually (gt_mem_nhds long)] with u a l h v z w y
  have t := applyBound hm l h (show odds u*(1-u)=u by
    exact div_mul_cancel₀ _ (by linarith)) v.le hr hl cl bp
    (show 0≤prize m by unfold prize;positivity) (show 0≤fee m by unfold fee;positivity)
    z.le w.le (fun i hi il => (a i hi il).le) y.le
  apply t.trans
  unfold Bridge.value base big
  exact le_of_eq (by ring)

end SharpT.Frontier.Integers
