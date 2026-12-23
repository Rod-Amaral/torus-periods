import TorusFiveArborExampleSame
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

theorem triples (M:Miss p δ) (hx:x<p^2) (hy:y<p^2) (hl:l<p^2)
    (nxy:x≠y) (nxl:x≠l) (nyl:y≠l):
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^6)
      (pair p (graph p δ) x) (pair p (graph p δ) y) (pair p (graph p δ) l):=by
  intro T
  by_cases xy:x%p=y%p
  · by_cases xl:x%p=l%p
    · exact same hx hy hl xy xl nxy nxl nyl T
    exact mixed M hx hy nxy xy xl T
  by_cases xl:x%p=l%p
  · exact mixed M hx hl nxl xl xy T.swap
  by_cases yl:y%p=l%p
  · exact mixed M hy hl nyl yl (Ne.symm xy) T.rotate
  exact parabola (fun i=>(graph_base p i δ).trans (sq_mod p i))
    (by decide:1≤2) (by decide:1≤6) xy xl yl T

theorem feasible (M:Miss p δ):Feasible p 2 7 (graph p δ):=by
  refine ⟨graph_lip _ _,?_⟩
  intro i hi j hj k hk ij ik jk line
  apply triples M hi hj hk ij ik jk
  obtain ⟨r,s,t,u,rx,ry,sx,sy⟩:=line
  simp only [Int.natCast_pow] at rx ry sx sy
  have B:Flat ((p:ℤ)^2) ((p:ℤ)^(6+1)) (Tree.pt p (graph p δ) i)
      (Tree.pt p (graph p δ) j) (Tree.pt p (graph p δ) k):=
    ⟨r*t,r*u,s*t,s*u,rx.symm,ry.symm,sx.symm,sy.symm,by ring⟩
  rw [pow_succ' _ 6,←one_mul ((p:ℤ)^2)] at B
  apply shrink one_ne_zero (Int.natCast_ne_zero.mpr (prime p).ne_zero) B <;>
    simp [pair,Tree.pt,mul_sub]

theorem allEarly (x:ℕ) (X:x<p):
    ¬FixedClass p 1 5 (graph p δ) x:=by
  intro Q
  have T:=(lastClass (a:=1) (D:=4) (by simpa using X:x<p^1)).mp Q
  exact varied X (T.lower (by have:=pos_cases p x;omega))

theorem few (odd:2<p) (T:Almost p 1 2 d (graph p δ)):d≤1:=by
  have X:0<p:=(prime p).pos
  have Y:1<p:=(prime p).one_lt
  have L (x:ℕ) (h:x<p) (e:2*x≤p) (B:DeepAt p 1 2 d (graph p δ) x):d≤1:=by
    by_contra! R
    apply varied h (δ:=δ)
    apply B.lower
    rw [pos,Nat.mod_eq_of_lt h,ite_eq_left e]
    omega
  rcases T 0 (by simpa using X) 1 (by simpa using Y) (by decide) with K|K
  · exact L _ X (by omega) K
  exact L _ Y (by omega) K

#print axioms feasible
#print axioms allEarly
#print axioms few

end Examples

end Divide

end Chain

end Torus
