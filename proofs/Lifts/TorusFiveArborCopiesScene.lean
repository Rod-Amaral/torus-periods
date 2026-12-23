import TorusFiveArborCopiesNorm
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

structure Scene (p n:ℕ) (f:ι→Point) (V W:Finset ι):Prop where
  co:(p*p^2).Coprime (2*n)
  full:Cap (p*2) (p^2*n) f
  left:safe p (p^2) f V
  right:safe p (p^2) f W
  vc:V.card=p*2
  wc:W.card=p*2
  col:∀i∈V,(f i).1 ≡ 0 [ZMOD 2]
  apart:Disjoint V W

def Same (p:ℕ) (f:ι→Point) (i j:ι):Prop:=
  first p f i=first p f j ∧ bottom p f i=bottom p f j ∧ top p f i=top p f j

noncomputable def common (p:ℕ) (f:ι→Point) (V W:Finset ι):Finset ι:=
  V.filter fun i=>∃j∈W,Same p f i j

def color (n:ℕ) (f:ι→Point) (i:ι):ZMod n:=(f i).2

theorem identical (E:Same p f i j):shade p (p^2) f i=shade p (p^2) f j:=by
  obtain ⟨X,Y,Z⟩:=E
  apply Prod.ext
  · exact (ZMod.intCast_eq_intCast_iff ..).mp X
  have K:(f i).2%p=(f j).2%p:=(ZMod.intCast_eq_intCast_iff ..).mp Y
  have A:((f i).2/p:ℤ) ≡ ((f j).2/p:ℤ) [ZMOD p]:=(ZMod.intCast_eq_intCast_iff ..).mp Z
  change (f i).2 ≡ (f j).2 [ZMOD ↑(p^2:ℕ)]
  rw [pow_two,Nat.cast_mul]
  have B:=Int.ModEq.mul_left' (c:=(p:ℤ)) A
  convert B.add_left ((f i).2%p) using 1
  · exact (Int.emod_add_mul_ediv _ _).symm
  rw [K,Int.emod_add_mul_ediv]

theorem Scene.charge (H:Scene p n f V W) (I:i∈V) (J:j∈V) (N:i≠j)
    (L:l∈W) (G:Line p (p^2) (f i) (f j) (f l)):color n f i≠color n f j:=by
  intro E
  have M:shade 2 n f i=shade 2 n f j:=Prod.ext ((H.col i I).trans (H.col j J).symm)
    ((ZMod.intCast_eq_intCast_iff ..).mp E)
  apply H.full i j l N (fun Z=>disjoint_left.mp H.apart I (Z.symm ▸ L))
    (fun Z=>disjoint_left.mp H.apart J (Z.symm ▸ L))
  exact (Torus.split H.co _ _ _).mpr ⟨G,shade_line.mp (dup (Or.inl M))⟩

theorem Scene.reserved (H:Scene p n f V W) (I:i∈common p f V W) (J:j∈V)
    (Z:color n f i=color n f j):i=j:=by
  obtain ⟨Y,l,L,E⟩:=mem_filter.mp I
  by_contra D
  exact H.charge Y J D L (shade_line.mp (dup (Or.inr (Or.inl (identical E))))) Z

#print axioms Scene.reserved

end Torus.Projection.Box.Copies.Secant
