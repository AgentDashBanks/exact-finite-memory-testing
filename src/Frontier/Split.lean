import Frontier.Windows

noncomputable section
namespace SharpT.Frontier
open Real

structure Tilt (x z c d a w : ℝ) : Prop where
  x2 : 2 ≤ x
  zp : 0 < z
  zh : z ≤ 1/2
  xz : x*z=1
  cp : 0 < c
  dp : 0 < d
  ce : c+z*c^2=1
  de : d+x*d^2=1
  al : 1 ≤ a
  wl : 1 ≤ w
  e : w*c^a=d
  one : 0 < slope (z*c^2) (x*d^2)
  two : slope ((1+x)*(z*c^2)) ((1+x)*d^2) < 0
  win : w ≤ 1+a*slope (z*c^2) (x*d^2)*(z*(1-z^2)/(1+z*(1-z^2))-z*c^2)
  lose : w ≤ 1+a*slope ((1+x)*(z*c^2)) ((1+x)*d^2)*
    ((1+x)*(z/(1+z*(1-z^2)+z))-(1+x)*(z*c^2))

variable {x z c d a w : ℝ} (t : Tilt x z c d a w)
include t

lemma piece {u v P h H : ℝ} {j k n e : ℕ}
    (hu : 0 ≤ u) (hp : 0 < P) (hh : 0 < h) (hH : 0 ≤ H)
    (hv : u^a ≤ w^k*v) (len : j+k ≤ e+n) :
    H*d^j*((h*u/P)/(h*c^j))^a * P^a ≤ w^e*w^n*(H*v) := by
  have cp := t.cp
  have wp := zero_lt_one.trans_le t.wl
  have vv := le_trans (rpow_nonneg hu a) hv
  rw [show h*u/P/(h*c^j)=u/(c^j)/P by field_simp; ring,
    div_rpow (by positivity) hp.le, div_rpow hu (by positivity),
    mul_assoc, mul_assoc,div_mul_cancel₀ _ (rpow_pos_of_pos hp a).ne',
    ← t.e, mul_pow]
  have r : (c^a)^j=(c^j)^a := by
    rw [← rpow_natCast_mul t.cp.le,← rpow_mul_natCast t.cp.le,mul_comm]
  rw [r,← pow_add]
  calc
    _ = H*(w^j*u^a) := by field_simp; ring
    _ ≤ H*(w^j*(w^k*v)) := by gcongr
    _ = w^(j+k)*(H*v) := by rw [pow_add]; ring
    _ ≤ _ := by
      have vp := nonneg_of_mul_nonneg_right vv (pow_pos wp k)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t.wl len) (by positivity)

lemma combine {U V M N h H g G : ℝ} {j k l m n e : ℕ}
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hp : 0 < h*U+g*V)
    (hh : 0 < h) (hH : 0 ≤ H) (hg : 0 < g) (hG : 0 ≤ G)
    (r : h*c^j+g*c^l=1) (s : H*d^j+G*d^l=1)
    (u : U^a ≤ w^k*M) (v : V^a ≤ w^m*N) (jlen : j+k ≤ e+n) (llen : l+m ≤ e+n)
    (paid : w^e ≤ 1+a*slope (h*c^j) (H*d^j)*(h*U/(h*U+g*V)-h*c^j)) :
    (h*U+g*V)^a ≤ w^n*(H*M+G*N) := by
  have cp := t.cp
  have dp := t.dp
  have wp := zero_lt_one.trans_le t.wl
  have b := paid.trans (tangent t.al (by positivity)
    (by linarith only [r,show 0 < g*c^l by positivity]) (by positivity)
    (by linarith only [s,show 0 ≤ G*d^l by positivity]) (by positivity)
    ((div_le_one hp).mpr (le_add_of_nonneg_right (by positivity))))
  unfold score at b
  rw [show 1-h*U/(h*U+g*V)=g*V/(h*U+g*V) by field_simp,
      show 1-h*c^j=g*c^l by linarith,
      show 1-H*d^j=G*d^l by linarith] at b
  apply le_of_mul_le_mul_left _ (pow_pos wp e)
  have q := mul_le_mul_of_nonneg_right b (rpow_nonneg hp.le a)
  rw [add_mul] at q
  rw [← mul_assoc,mul_add]
  exact q.trans (add_le_add (piece t hu hp hh hH u jlen) (piece t hv hp hg hG v llen))

lemma binary_step {U V M N : ℝ} {k m n e : ℕ}
    (hu : 0 ≤ U) (hv : 0 < V)
    (u : U^a ≤ w^k*M) (v : V^a ≤ w^m*N) (jlen : 2+k ≤ e+n) (llen : 1+m ≤ e+n)
    (paid : w^e ≤ 1+a*slope (z*c^2) (x*d^2)*(z*U/(V+z*U)-z*c^2)) :
    (V+z*U)^a ≤ w^n*(N+x*M) := by
  have hz := t.zp
  have hx := t.x2
  have b := combine t (h:=z) (g:=1) (H:=x) (G:=1) hu hv.le (by positivity)
    hz (by linarith) zero_lt_one zero_le_one (by linarith [t.ce]) (by linarith [t.de])
    u v jlen llen (by rw [one_mul,add_comm (z*U)]; exact paid)
  rwa [one_mul,one_mul,add_comm (z*U),add_comm (x*M)] at b

lemma triple_step {U V M N : ℝ} {k m n e : ℕ}
    (hu : 0 < U) (hv : 0 ≤ V)
    (u : U^a ≤ w^k*M) (v : V^a ≤ w^m*N) (jlen : 2+k ≤ e+n) (llen : 3+m ≤ e+n)
    (paid : w^e ≤ 1+a*slope ((1+x)*(z*c^2)) ((1+x)*d^2)*
      ((1+x)*(z*U/(U+z*V+z*U))-(1+x)*(z*c^2))) :
    (U+z*V+z*U)^a ≤ w^n*(M+x*N+x*M) := by
  have hz := t.zp
  have hx := t.x2
  have xz := t.xz
  have he : (1+x)*z*U+z*V=U+z*V+z*U := by linarith only [congrArg (· * U) xz]
  have b := combine t (h:=(1+x)*z) (g:=z) (H:=1+x) (G:=x) hu.le hv (by rw [he]; positivity)
    (by positivity) (by positivity) hz (by linarith)
    (by linarith only [t.ce,congrArg (c * ·) t.ce,congrArg (· * c^2) xz])
    (by linarith only [t.de,congrArg (d * ·) t.de]) u v jlen llen
    (by rw [he,mul_assoc (1+x) z (c^2),mul_assoc (1+x) z U,mul_div_assoc]; exact paid)
  rwa [he,show (1+x)*M+x*N=M+x*N+x*M by ring] at b
end SharpT.Frontier
