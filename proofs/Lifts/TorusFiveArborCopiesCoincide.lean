import TorusFiveArborCopiesArc
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

theorem coincidence (Q:q.Prime) (P:Duo.Sufficient q p)
    (C:(p*p^2).Coprime (q*q^b)) (H:Cap (p*q) (p^2*q^b) f)
    (X:∀i∈V,∀j∈V,col q (f i)=col q (f j))
    (Y:∀i∈W,∀j∈W,col q (f i)=col q (f j))
    (M:safe p (p^2) f V) (N:safe p (p^2) f W)
    (D:Disjoint V W) (L:Curve f V z A) (R:Curve f W z B):A=B:=by
  choose e I U using L.get
  choose h J T using R.get
  exact Duo.coincide Q P (L.arc M) (R.arc N)
    (clear C H X D I J U T) (clear C H Y D.symm J I T U)

theorem Scene.share (H:Scene p (2^b) f V W) (P:23≤p) (Y:∀i∈W,(f i).1 ≡ 1 [ZMOD 2])
    (I:i∈V) (J:j∈W) (E:bottom p f i=bottom p f j):i∈common p f V W:=by
  obtain ⟨A,L⟩:=graph (by omega) H.left H.vc (z:=bottom p f i) ⟨i,mem_filter.mpr ⟨I,rfl⟩⟩
  obtain ⟨B,R⟩:=graph (by omega) H.right H.wc (z:=bottom p f i) ⟨j,mem_filter.mpr ⟨J,E.symm⟩⟩
  have K:=coincidence Nat.prime_two (Exchange.sufficient P) H.co H.full
    (fun x X y F=>(ZMod.intCast_eq_intCast_iff ..).mpr ((H.col x X).trans (H.col y F).symm))
    (fun x X y F=>(ZMod.intCast_eq_intCast_iff ..).mpr ((Y x X).trans (Y y F).symm))
    H.left H.right H.apart L R
  obtain ⟨l,T,X,U,G⟩:=R.get (first p f i)
  exact mem_filter.mpr ⟨I,l,T,X.symm,U.symm,(L.lies i I rfl).trans (by rw [K,G])⟩

#print axioms coincidence
#print axioms Scene.share

end Torus.Projection.Box.Copies.Secant
