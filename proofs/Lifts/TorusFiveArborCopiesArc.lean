import TorusFiveArborCopiesColor
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

omit [Fact p.Prime] in
theorem At.ne (X:At f z A x i) (Y:At f z A y j) (N:x≠y):i≠j:=by
  intro E
  exact N (by rw [←X.1,←Y.1,E])

theorem At.line (X:At f z A x i) (Y:At f z A y j) (Z:At f z B w l)
    (D:det (x,A x) (y,A y) (w,B w)=0):Line p (p^2) (f i) (f j) (f l):=by
  apply Paired.restore (Y.2.1.trans X.2.1.symm) (Z.2.1.trans X.2.1.symm)
  rw [plane_line (prime p)]
  change (first p f j-first p f i)*(top p f l-top p f i)=
    (top p f j-top p f i)*(first p f l-first p f i)
  rw [X.1,Y.1,Z.1,X.2.2,Y.2.2,Z.2.2]
  exact sub_eq_zero.mp D

theorem Curve.arc (G:Curve f V z A) (H:safe p (p^2) f V):Arc (Parabola.graph A):=by
  intro a X b Y c Z U V₁ W D
  obtain ⟨x,_,rfl⟩:=mem_image.mp X
  obtain ⟨y,_,rfl⟩:=mem_image.mp Y
  obtain ⟨t,_,rfl⟩:=mem_image.mp Z
  obtain ⟨i,I,M⟩:=G.get x
  obtain ⟨j,J,N⟩:=G.get y
  obtain ⟨l,L,P⟩:=G.get t
  exact H i I j J l L (M.ne N fun E=>U (congrArg _ E)) (M.ne P fun E=>V₁ (congrArg _ E))
    (N.ne P fun E=>W (congrArg _ E)) (M.line N P D)

theorem clear (C:(p*p^2).Coprime (q*q^b)) (H:Cap (p*q) (p^2*q^b) f)
    (X:∀i∈V,∀j∈V,col q (f i)=col q (f j)) (D:Disjoint V W)
    (I:∀x,e x∈V) (J:∀x,h x∈W)
    (L:∀x,At f z A x (e x)) (R:∀x,At f z B x (h x)):
    Spin.Clear q b A B (f ∘ e) (f ∘ h):=by
  refine ⟨fun x y=>X _ (I x) _ (I y),?_⟩
  intro x y t N U T
  have K (a:ZMod p):e a≠h t:=by
    intro E
    exact disjoint_left.mp D (I a) (E.symm ▸ J t)
  exact H _ _ _ ((L x).ne (L y) N) (K x) (K y)
    ((Torus.split C _ _ _).mpr ⟨(L x).line (L y) (R t) U,T⟩)

#print axioms clear

end Torus.Projection.Box.Copies.Secant
