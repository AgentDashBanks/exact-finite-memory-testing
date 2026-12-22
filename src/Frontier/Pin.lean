import Frontier.Windows
noncomputable section
namespace SharpT.Frontier
open Finset Real
abbrev Label := ℕ → Bool
def sites (l : Label) (n : ℕ) := (Ioo 0 n).filter (fun i => l i = true)
def P (s : Word) (l : Label) (v : ℝ) (n : ℕ) :=
  ∑ r ∈ paths s 0 n, v^(Bset l n r).card
variable {n i : ℕ} {s : Word} {l : Label}

lemma flat (h : sites l n = ∅) (v : ℝ) : P s l v n = Z s v n := by
  apply sum_congr rfl
  intro r hr
  have p := mem_paths.mp hr
  have e : Bset l n r = Icc 0 n \ r := by
    ext j
    by_cases hj : 0 < j ∧ j < n
    · have f : l j ≠ true := fun a => by
        have : j ∈ sites l n := mem_filter.mpr ⟨mem_Ioo.mpr hj,a⟩
        simp [h] at this
      simp [Bset,hj,show l j=false by simpa using f, hj.2.le]
    · simp only [Bset,mem_filter,mem_Ioo,mem_sdiff,mem_Icc]
      have := p.2.1
      have := p.2.2.1
      by_cases a : j=0
      · simp [a,p.2.1]
      by_cases b : j=n
      · simp [b,p.2.2.1]
      simp [hj,show ¬j ≤ n by omega]
  rw [e,card_sdiff p.1,Nat.card_Icc,Nat.sub_zero]

lemma transport (hi : 0 < i) (hn : i < n) (p : ℕ → Prop) [DecidablePred p] :
    ((Ioo 0 (n-1)).filter (fun j => p (skipE i j))).image (skipE i) =
      ((Ioo 0 n).filter p).erase i := by
  ext k
  simp only [mem_image,mem_filter,mem_Ioo,mem_erase]
  constructor
  · rintro ⟨j,⟨hj,h⟩,rfl⟩
    exact ⟨by unfold skipE; split <;> omega,by unfold skipE; split <;> omega,h⟩
  · rintro ⟨e,hl,hp⟩
    rcases lt_or_gt_of_ne e with a|a
    · exact ⟨k,⟨by omega,by simpa [skipE,a]⟩,by simp [skipE,a]⟩
    · have z : skipE i (k-1)=k := by unfold skipE; split <;> omega
      exact ⟨k-1,⟨by omega,by rwa [z]⟩,z⟩

lemma image_inj (i : ℕ) : Function.Injective (fun r : Finset ℕ => r.image (skipE i)) := by
  intro a b h
  dsimp at h
  ext j
  have k := (skipE_strictMono i).injective
  simpa only [k.mem_finset_image] using (show skipE i j ∈ a.image (skipE i) ↔
    skipE i j ∈ b.image (skipE i) by rw [h])

lemma skipped (hi : 0 < i) (hn : i < n) (v : ℝ) :
    (∑ r ∈ (paths s 0 n).filter (i ∉ ·), v^(Bset l n r).card) =
    v^(if l i then 0 else 1 : ℕ) * P (skipS s i) (l ∘ skipE i) v (n-1) := by
  rw [skip_paths hi hn,sum_image (image_inj i).injOn,P,mul_sum]
  apply sum_congr rfl
  intro r _
  have e : (Bset (l ∘ skipE i) (n-1) r).image (skipE i) =
      (Bset l n (r.image (skipE i))).erase i := by
    unfold Bset
    rw [← transport hi hn]
    simp only [Function.comp_apply, (skipE_strictMono i).injective.mem_finset_image]
  have ni : i ∉ r.image (skipE i) := by
    intro h
    obtain ⟨k,_,e⟩ := mem_image.mp h
    unfold skipE at e
    split at e <;> omega
  rw [← pow_add,← card_image_of_injective (Bset (l ∘ skipE i) (n-1) r) (skipE_strictMono i).injective,e]
  cases a : l i
  · have h : i ∈ Bset l n (r.image (skipE i)) := by simp only [Bset,mem_filter,mem_Ioo,hi,hn,ni,a]; simp
    rw [card_erase_of_mem h]
    have := card_pos.mpr (show (Bset l n (r.image (skipE i))).Nonempty from ⟨_,h⟩)
    simp only [Bool.false_eq_true,↓reduceIte]
    congr 1
    omega
  · have h : i ∉ Bset l n (r.image (skipE i)) := by simp only [Bset,mem_filter,ni,a]; simp
    rw [erase_eq_of_not_mem h]; simp

lemma visited (hi : 0 < i) (hn : i < n) (hl : l i=true) (v : ℝ) :
    (∑ r ∈ (paths s 0 n).filter (i ∈ ·), v^(Bset l n r).card) =
    v * P (visitS s i) (Function.update l i false) v n := by
  rw [visit_paths hn.le,P,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [← visit_paths hn.le] at hr
  have h := (mem_filter.mp hr).2
  have e : Bset (Function.update l i false) n r = (Bset l n r).erase i := by
    ext j
    by_cases a : j=i
    · simp [Bset,a,h]
    · simp [Bset,a]
  have u : i ∈ Bset l n r := by simp [Bset,hi,hn,h,hl]
  rw [e,← pow_succ',card_erase_add_one u]
end SharpT.Frontier
