import Frontier.Ratio
import Frontier.Resolve
noncomputable section
namespace SharpT.Graph
open Real Finset Frontier
variable {G : Graph} {R : Finset ℕ} {m t i : ℕ} {p q x b C : ℝ}

lemma visits_bound (law : Law x b C) (irr : G.Irred) (sub : R ⊆ G.V)
    (hm : m ∈ G.V) (out : m ∉ R) (hp : 0 < p) (hq : 0 < q) (e : x*q=p)
    (ht : t ∈ R) (i : ℕ) :
    G.visits R m p q i t ≤ exp ((R.card+1:ℝ)*price x b C)*(G.visits R m q p i t)^b := by
  let H := G.reset R m i
  have hm' : m ∈ H.V := mem_insert_self _ _
  have ht' : t ∈ H.V := mem_insert_of_mem ht
  have tr : (H.trees m).Nonempty := tree_exists hm' (fun _ h => reset_conn irr sub hm out i h)
  have h := ratio_bound law ht' hm' tr (reset_conn irr sub hm out i ht')
  have id (a d : ℝ) (ha : 0 < a) :
      G.visits R m a d i t = H.Pw t (d/a) / H.Pw m (d/a) := by
    change H.tw a d t / H.tw a d m = _
    rw [tw_eq ha ht',tw_eq ha hm',mul_div_mul_left _ _ (by positivity)]
  have xq : p/q=x := (div_eq_iff hq.ne').mpr e.symm
  have sz : H.V.card = R.card+1 := card_insert_of_not_mem out
  rw [id p q hp,id q p hq,← inv_div p q,xq]
  rwa [sz,Nat.cast_add,Nat.cast_one] at h
lemma visits_precise (law : Law x b C) (irr : G.Irred) (sub : R ⊆ G.V)
    (hm : m ∈ G.V) (out : m ∉ R) (hp : 0 < p) (hq : 0 < q) (e : x*q=p)
    (ht : t ∈ R) (i : ℕ) :
    G.visits R m p q i t ≤ exp (log C + R.card*price x b C)*(G.visits R m q p i t)^b := by
  let H := G.reset R m i
  have hm' : m ∈ H.V := mem_insert_self _ _
  have ht' : t ∈ H.V := mem_insert_of_mem ht
  have tr : (H.trees m).Nonempty := tree_exists hm' (fun _ h => reset_conn irr sub hm out i h)
  have h := ratio_precise law ht' hm' tr (reset_conn irr sub hm out i ht')
  have id (a d : ℝ) (ha : 0 < a) :
      G.visits R m a d i t = H.Pw t (d/a) / H.Pw m (d/a) := by
    change H.tw a d t / H.tw a d m = _
    rw [tw_eq ha ht',tw_eq ha hm',mul_div_mul_left _ _ (by positivity)]
  have xq : p/q=x := (div_eq_iff hq.ne').mpr e.symm
  have sz : H.V.card = R.card+1 := card_insert_of_not_mem out
  rw [id p q hp,id q p hq,← inv_div p q,xq]
  rwa [sz,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
end SharpT.Graph
