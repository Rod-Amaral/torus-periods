import TorusFiveArborExampleMixed
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

namespace Examples
variable {δ:ℤ}

theorem parabola (G:∀i,w i≡(i:ℤ)^2 [ZMOD p]) (A:1≤a) (B:1≤b)
    (xy:x%p≠y%p) (xl:x%p≠l%p) (yl:y%p≠l%p):
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^b) (pair p w x) (pair p w y) (pair p w l):=by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have E:=dvd_pow_self (p:ℤ) (show a≠0 by omega)
  have F:=dvd_pow_self (p:ℤ) (show b≠0 by omega)
  have T:=(hy.of_dvd F).trans ((G y).sub (G x))
  have U:=(hw.of_dvd F).trans ((G l).sub (G x))
  have det:=((hx.of_dvd E).mul U).sub (T.mul (hz.of_dvd E))
  simp only [pair,e,sub_self] at det
  have hd:(p:ℤ)∣((y:ℤ)-x)*(l-x)*(l-y):=by
    convert Int.modEq_zero_iff_dvd.mp det.symm using 1
    ring
  have P:=Nat.prime_iff_prime_int.mp (prime p)
  rw [P.dvd_mul,P.dvd_mul,←Int.modEq_iff_dvd,←Int.modEq_iff_dvd,←Int.modEq_iff_dvd,
    Int.natCast_modEq_iff,Int.natCast_modEq_iff,Int.natCast_modEq_iff] at hd
  exact hd.elim (fun h=>h.elim xy xl) yl

theorem same (hx:x<p^2) (hy:y<p^2) (hl:l<p^2)
    (xy:x%p=y%p) (xl:x%p=l%p) (nxy:x≠y) (nxl:x≠l) (nyl:y≠l):
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^6)
      (pair p (graph p δ) x) (pair p (graph p δ) y) (pair p (graph p δ) l):=by
  intro T
  have lt {u:ℕ} (H:u<p^2):u/p<p:=(Nat.div_lt_iff_lt_mul (prime p).pos).mpr (by rwa [←pow_two])
  have ne {u v:ℕ} (hu:u<p^2) (hv:v<p^2) (E:u%p=v%p) (N:u≠v):u/p%p≠v/p%p:=by
    rw [Nat.mod_eq_of_lt (lt hu),Nat.mod_eq_of_lt (lt hv)]
    intro K
    have Q:=Nat.mod_add_div u p
    rw [E,K,Nat.mod_add_div] at Q
    exact N Q.symm
  have:=pos_cases p x
  apply parabola (sq_mod p) (le_refl 1) (by omega:1≤6-pos p x)
    (ne hx hy xy nxy) (ne hx hl xl nxl) (ne hy hl (xy.symm.trans xl) nyl)
  have Z:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  have E:(p:ℤ)^6=(p:ℤ)^(pos p x)*p^(6-pos p x):=by rw [←pow_add,show pos p x+(6-pos p x)=6 by omega]
  rw [pow_two,E] at T
  rw [pow_one]
  exact shrink Z (pow_ne_zero _ Z) T (diff_digit xy.symm) (inside xy)
    (diff_digit xl.symm) (inside xl)

#print axioms same

end Examples

end Divide

end Chain

end Torus
