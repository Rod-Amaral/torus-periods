import TorusFiveArborChainTriples
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

theorem prepend (H:Feasible p a (a+d+1) z) (S:Short p a (d+1) z)
    (tail:Feasible p k (b+1) w) (ab:k≤b+1):
    Feasible p (a+k) (a+d+1+b+1) (join p a (d+1) z w):=by
  refine ⟨compatible _ _ H.lip tail.lip,?_⟩
  intro i hi j hj l hl ij il jl line
  apply triples H S tail ab hi hj hl ij il jl
  obtain ⟨r,s,t,u,rx,ry,sx,sy⟩:=line
  simp only [Int.natCast_pow] at rx ry sx sy
  have flat:Digits.Flat ((p:ℤ)^(a+k)) ((p:ℤ)^(a+d+1+b+1))
      (Tree.pt p (join p a (d+1) z w) i) (Tree.pt p (join p a (d+1) z w) j)
        (Tree.pt p (join p a (d+1) z w) l):=
    ⟨r*t,r*u,s*t,s*u,rx.symm,ry.symm,sx.symm,sy.symm,by ring⟩
  rw [pow_succ' _ (a+d+1+b),←one_mul ((p:ℤ)^(a+k))] at flat
  apply shrink one_ne_zero (Int.natCast_ne_zero.mpr (prime p).ne_zero) flat <;>
    simp [pair,Tree.pt,mul_sub]

theorem growth (H:Feasible p a (a+d+1) z)
    (empty:∀x<p^a,load a d (0:ZMod p) z x=0) (hk:0<k):
    heightIndex p (a+k)≤a+d+1+heightIndex p k:=by
  obtain ⟨w,T⟩:=attained p hk
  have le:=index_le p hk
  obtain ⟨b,e⟩:=Nat.exists_eq_succ_of_ne_zero (show heightIndex p k≠0 by omega)
  rw [e] at le T ⊢
  exact (feasible_iff (show 0<a+k by omega) (by omega:a+k≤a+d+1+b.succ)).mp
    ⟨_,prepend H ((short_iff z).mpr empty) T le⟩

theorem iterate (H:Feasible p a (a+d+1) z)
    (empty:∀x<p^a,load a d (0:ZMod p) z x=0) (hk:0<k) (n:ℕ):
    heightIndex p (n*a+k)≤n*(a+d+1)+heightIndex p k:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have T:=growth H empty (by omega:0<n*a+k)
    rw [Nat.succ_mul,Nat.succ_mul]
    rw [show n*a+a+k=a+(n*a+k) by omega]
    omega

#print axioms growth
#print axioms iterate

end Chain

end Torus
