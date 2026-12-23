import TorusFiveArborPivotCurveOrder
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

namespace Twins
open Examples Torus.Compression.Pivot.Rows

theorem mixed (hx:x<p^2) (hy:y<p^2) (ne:x≠y)
    (Q:x%p=y%p) (N:x%p≠l%p):
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^5)
      (pair p (curve p) x) (pair p (curve p) y) (pair p (curve p) l):=by
  rintro ⟨X,Y,Z,W,hX,hY,hZ,hW,eq⟩
  obtain ⟨d,D,neq,K⟩:=orders N
  have A:Exact p 1 ((y:ℤ)-x):=by
    constructor
    · rw [pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
      exact Q
    exact fun T=>ne ((mod_nat.mp T).eq_of_lt_of_lt hx hy)
  have B:¬(p:ℤ) ∣ Z:=by
    intro T
    have V:=(hZ.of_dvd (dvd_pow_self _ (by decide:2≠0))).dvd_iff.mp T
    change (p:ℤ) ∣ (l:ℤ)-x at V
    rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at V
    exact N V
  have R:=forced (agree hX.symm (by decide:1<2) A) (agree hW.symm (by omega:d<5) K) B eq
  have:=inside_order Q (agree hY (by omega:1+d<5) R)
  omega


theorem same (hx:x<p^2) (hy:y<p^2) (hl:l<p^2)
    (xy:x%p=y%p) (xl:x%p=l%p) (nxy:x≠y) (nxl:x≠l) (nyl:y≠l):
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^5)
      (pair p (curve p) x) (pair p (curve p) y) (pair p (curve p) l):=by
  intro T
  have lt {u:ℕ} (H:u<p^2):u/p<p:=(Nat.div_lt_iff_lt_mul (prime p).pos).mpr (by rwa [←pow_two])
  have ne {u v:ℕ} (hu:u<p^2) (hv:v<p^2) (E:u%p=v%p) (N:u≠v):u/p%p≠v/p%p:=by
    rw [Nat.mod_eq_of_lt (lt hu),Nat.mod_eq_of_lt (lt hv)]
    intro K
    have Q:=Nat.mod_add_div u p
    rw [E,K,Nat.mod_add_div] at Q
    exact N Q.symm
  apply parabola (sq_mod p) (le_refl 1) (by omega:1≤5-2)
    (ne hx hy xy nxy) (ne hx hl xl nxl) (ne hy hl (xy.symm.trans xl) nyl)
  have Z:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  have E:(p:ℤ)^5=(p:ℤ)^(2)*p^(5-2):=by rw [←pow_add,show 2+(5-2)=5 by omega]
  rw [pow_two,E] at T
  rw [pow_one]
  exact shrink Z (pow_ne_zero _ Z) T (diff_digit xy.symm) (inner xy)
    (diff_digit xl.symm) (inner xl)


theorem triples (hx:x<p^2) (hy:y<p^2) (hl:l<p^2)
    (nxy:x≠y) (nxl:x≠l) (nyl:y≠l):
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^5)
      (pair p (curve p) x) (pair p (curve p) y) (pair p (curve p) l):=by
  intro T
  by_cases xy:x%p=y%p
  · by_cases xl:x%p=l%p
    · exact same hx hy hl xy xl nxy nxl nyl T
    exact mixed hx hy nxy xy xl T
  by_cases xl:x%p=l%p
  · exact mixed hx hl nxl xl xy T.swap
  by_cases yl:y%p=l%p
  · exact mixed hy hl nyl yl (Ne.symm xy) T.rotate
  exact parabola (fun i=>(base p i).trans (sq_mod p i))
    (by decide:1≤2) (by decide:1≤5) xy xl yl T

theorem feasible:Feasible p 2 6 (curve p):=by
  refine ⟨compatible _,?_⟩
  intro i hi j hj k hk ij ik jk line
  apply triples hi hj hk ij ik jk
  obtain ⟨r,s,t,u,rx,ry,sx,sy⟩:=line
  simp only [Int.natCast_pow] at rx ry sx sy
  have B:Flat ((p:ℤ)^2) ((p:ℤ)^(5+1)) (Tree.pt p (curve p) i)
      (Tree.pt p (curve p) j) (Tree.pt p (curve p) k):=
    ⟨r*t,r*u,s*t,s*u,rx.symm,ry.symm,sx.symm,sy.symm,by ring⟩
  rw [pow_succ' _ 5,←one_mul ((p:ℤ)^2)] at B
  apply shrink one_ne_zero (Int.natCast_ne_zero.mpr (prime p).ne_zero) B <;>
    simp [pair,Tree.pt,mul_sub]


#print axioms mixed
#print axioms same
#print axioms feasible

end Twins

end Divide

end Chain

end Torus
