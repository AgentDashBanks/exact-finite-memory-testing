import Frontier.BridgeVector
import Frontier.BridgeRec
import Frontier.BridgeCode
noncomputable section
namespace SharpT.Frontier.Nine.Bridge
open Real Grade Filter Topology

open Packed
abbrev H := Fin 1945
def depth (h : H) := histLen histories h.val
def code (h : H) := histCode histories h.val
def number (q : H) (j : ℕ) := q.val*4+j
lemma num_lt (q : H) {j : ℕ} (hj : j < 4) : number q j < 7780 := by unfold number; omega
lemma links (q : H) {j : ℕ} (hj : j < 4) :
    let i := number q j
    let t := fieldAt targets 12 i
    t < 1945 ∧ 0 < depth q ∧ depth q ≤ 10 ∧ 0 < histLen histories t ∧
      histLen histories t ≤ depth q+1 ∧
      (code q*4+j) % (4^histLen histories t) = histCode histories t := by
  have h := run_spec linked (num_lt q hj)
  simp only [link,Bool.and_eq_true,decide_eq_true_eq,
    show number q j/4=q.val by unfold number; omega,show number q j%4=j by unfold number; omega] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
def target (q : H) (j : ℕ) (hj : j < 4) : H := ⟨fieldAt targets 12 (number q j),(links q hj).1⟩
lemma lett (s : Word) (i : ℕ) : letter s i < 4 := by unfold letter; omega
def vertex (s : Word) : ℕ → H
  | 0 => ⟨0, by decide⟩
  | i+1 => target (vertex s i) (letter s i) (lett s i)

lemma trim (v : Side) (m k n : ℕ) (h : k ≤ n) (q : V) :
    ∃ r, applyWord v n m q = applyWord v k m r := by
  induction k generalizing n m with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨r,hr⟩ := ih (m/4) n (by omega)
      exact ⟨r,by rw [applyWord,applyWord,hr]⟩
lemma reduce (v : Side) (m k n : ℕ) (h : k ≤ n) (q : V) :
    applyWord v k (m % (4^n)) q = applyWord v k m q := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have u : (m % (4^(n+1))) % 4 = m%4 :=
        Nat.mod_mod_of_dvd _ (dvd_pow_self 4 (by omega))
      rw [applyWord,applyWord,u,pow_succ',Nat.mod_mul_right_div_self,ih (m/4) n (by omega)]

lemma recent (s : Word) (v : Side) (i : ℕ) :
    ∃ r, state s v i = applyWord v (min i (depth (vertex s i))) (code (vertex s i)) r := by
  induction i with
  | zero => exact ⟨seed,by rw [Nat.zero_min]; rfl⟩
  | succ i ih =>
    obtain ⟨r,hr⟩ := ih
    let h := vertex s i
    let t := vertex s (i+1)
    let j := letter s i
    have hj := lett s i
    have m : depth t ≤ depth h+1 := (links h hj).2.2.2.2.1
    have c : (code h*4+j)%(4^depth t) = code t := (links h hj).2.2.2.2.2
    have a : state s v (i+1) = applyWord v (min i (depth h)+1) (code h*4+j) r := by
      rw [state,hr,applyWord,show (code h*4+j)%4=j by unfold j; omega,
        show (code h*4+j)/4=code h by unfold j; omega]
    obtain ⟨z,e⟩ := trim v (code h*4+j) (min (i+1) (depth t)) (min i (depth h)+1) (by omega) r
    refine ⟨z,?_⟩
    change state s v (i+1) = applyWord v (min (i+1) (depth t)) (code t) z
    rw [a,e,← c,reduce _ _ _ _ (min_le_right _ _)]

lemma history (s : Word) (v : Side) {i : ℕ} (hi : 10 ≤ i) :
    ∃ r, state s v i = applyWord v (depth (vertex s i)) (code (vertex s i)) r := by
  have h := recent s v i
  rw [min_eq_right ((links (vertex s i) (lett s i)).2.2.1.trans hi)] at h
  exact h

lemma last (q : H) {j : ℕ} (hj : j < 4) : code (target q j hj)%4=j := by
  have a : 0 < depth (target q j hj) := (links q hj).2.2.2.1
  have c : (code q*4+j)%(4^depth (target q j hj))=code (target q j hj) := (links q hj).2.2.2.2.2
  rw [← c,Nat.mod_mod_of_dvd _ (dvd_pow_self 4 a.ne')]
  omega

end SharpT.Frontier.Nine.Bridge
