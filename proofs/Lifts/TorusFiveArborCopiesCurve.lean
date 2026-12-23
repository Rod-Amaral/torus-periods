import TorusFiveArborTiltSafeCurve
import TorusFiveArborCopiesScene
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

def At (f:ι→Point) (z:ZMod p) (A:ZMod p→ZMod p) (x:ZMod p) (i:ι):Prop:=
  first p f i=x ∧ bottom p f i=z ∧ top p f i=A x

structure Curve (f:ι→Point) (V:Finset ι) (z:ZMod p) (A:ZMod p→ZMod p):Prop where
  poly:Quadratic A
  get:∀x,∃i∈V,At f z A x i
  lies:∀i∈V,bottom p f i=z → top p f i=A (first p f i)

theorem graph (P:2<p) (H:safe p (p^2) f V) (E:V.card=p*2)
    (Q:(Rigid.piece f V z).Nonempty):∃A,Curve f V z A:=by
  obtain ⟨F,a,b,c,N,T⟩:=H.curve P E Q
  refine ⟨fun x=>a*x^2+b*x+c,⟨a,b,c,N,fun _=>rfl⟩,fun x=>?_,fun i I L=>T i (mem_filter.mpr ⟨I,L⟩)⟩
  obtain ⟨i,X,R⟩:=F.onto x
  obtain ⟨I,Z⟩:=mem_filter.mp X
  exact ⟨i,I,R,Z,by rw [T i X,R]⟩

theorem private_slot (H:Curve f W z B) (X:At f z A x i)
    (D:A x≠B x):i∉common p f V W:=by
  intro I
  obtain ⟨_,j,J,P,Q,R⟩:=mem_filter.mp I
  apply D
  rw [←X.2.2,R,H.lies j J (Q.symm.trans X.2.1),←P,X.1]

theorem Scene.forces (H:Scene p n f V W) (G:Curve f W z B)
    (X:At f z A x i) (Y:At f z A y j) (I:i∈V) (J:j∈V)
    (C:Cross A B x y):color n f i≠color n f j:=by
  obtain ⟨N,_,t,R⟩:=C
  obtain ⟨l,L,U⟩:=G.get t
  apply H.charge I J (fun E=>N (by rw [←X.1,←Y.1,E])) L
  apply Paired.restore (Y.2.1.trans X.2.1.symm) (U.2.1.trans X.2.1.symm)
  rw [plane_line (prime p)]
  change (first p f j-first p f i)*(top p f l-top p f i)=
    (top p f j-top p f i)*(first p f l-first p f i)
  rwa [X.1,Y.1,U.1,X.2.2,Y.2.2,U.2.2]

#print axioms Scene.forces

end Torus.Projection.Box.Copies.Secant
