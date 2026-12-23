import TorusFiveArborBellFinal
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

theorem budget (hm:0<m) (A:Half m n k f V) (hn:0<n)
    (J:m*(n*k)≤V.card+d) (U:Local m u):n*k≤(pick m u f V).card+d:=by
  apply lower_bound hm _ J
  exact fun z=>bound_sum hn (A _ (fun j D x y Q=>(U j D x y Q).add_right _))

theorem uniform (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (A:Bound (p^a) 2 f V) (J:p^a*2≤V.card+d) (U:Local (p^a) u)
    (Z:2<(pick (p^a) u f V).card):∀i∈V,∀j∈V,Near.digit p f i=Near.digit p f j:=by
  intro i I j K
  by_contra N
  have E:=split_above hp ha A (by omega) I K N
  exact Z.not_ge ((complete_split hp E).safe (Nat.pow_pos hp.pos) U)

theorem constant (hp:p.Prime) (ha:2≤a) (D:d<edge p a) (hm:0<m)
    (A:Half m (p^a) 2 f V) (J:2*(m*p^a)≤V.card+d)
    (U:Local m u) (W:Local (p^a) w) (Z:2<(pick (p^a) w f (pick m u f V)).card):
    ∀i∈pick m u f V,∀j∈pick m u f V,Near.digit p f i=Near.digit p f j:=
  uniform hp ha D (A _ U)
    (budget hm A (Nat.pow_pos hp.pos) (by rwa [←mul_assoc,mul_comm _ 2]) U) W Z

theorem agree (ha:0<a) (H:Near.Apart p a P Q):P.2≡Q.2 [ZMOD p]:=by
  rw [Int.modEq_iff_dvd]
  simpa using H.2 0 ha (by simp)

theorem equal (ha:0<a) (H:Near.Apart p a (f i) (f j)):
    Near.digit p f i=Near.digit p f j:=
  (ZMod.intCast_eq_intCast_iff _ _ _).mpr (agree ha H)

theorem equal_all (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (A:Bound (p^a) 2 f V) (J:p^a*2≤V.card+d)
    (I:i∈V) (K:j∈V) (N:i≠j) (E:Near.digit p f i=Near.digit p f j)
    (P:Pass (p^a) t c (f i)) (Q:Pass (p^a) t c (f j)):
    ∀l∈V,Near.digit p f i=Near.digit p f l:=by
  intro l L
  by_contra F
  obtain ⟨b,B⟩:=split_above hp ha A (by omega) I L F
  have X:b i≠b j:=fun e=>exclude (B _ I _ K N e) P Q
  have Y:b i≠b l:=fun e=>F (equal (by omega) (B _ I _ L (fun R=>F (by rw [R])) e))
  have Z:b j≠b l:=fun e=>F (E.trans (equal (by omega) (B _ K _ L (fun R=>F (by rw [←R,E])) e)))
  cases A:b i <;> cases B:b j <;> cases C:b l <;>simp_all only [ne_eq,not_true_eq_false]

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
