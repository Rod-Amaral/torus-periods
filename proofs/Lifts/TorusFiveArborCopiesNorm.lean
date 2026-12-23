import TorusFiveArborCopiesTri
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

def Quadratic (A:ZMod p→ZMod p):Prop:=
  ∃a b c:ZMod p,a≠0 ∧ ∀x,A x=a*x^2+b*x+c

def Cross (A B:ZMod p→ZMod p) (x y:ZMod p):Prop:=
  x≠y ∧ A x≠B x ∧ ∃t,(y-x)*(B t-A x)=(A y-A x)*(t-x)

theorem triangles (T:Triangles p) (H:Quadratic A) (J:Quadratic B)
    (E:A u=B u) (N:A≠B):∃x y z,Cross A B x y ∧ Cross A B y z ∧ Cross A B z x:=by
  obtain ⟨a,b,c₀,P,H⟩:=H
  obtain ⟨e,g,h,Q,J⟩:=J
  let c:ZMod p:=(e-a)/a
  let d:ZMod p:=(2*u*(e-a)+g-b)/a
  have C:a*c=e-a:=by unfold c;field_simp
  have D:a*d=2*u*(e-a)+g-b:=by unfold d;field_simp
  have calcD (x:ZMod p):B (u+x)-A (u+x)=a*delta c d x:=by
    rw [H,J] at E
    rw [H,J,delta]
    linear_combination -E - x^2*C - x*D
  have R:c+1≠0:=by
    intro W
    apply Q
    linear_combination a*W-C
  have L:c≠0 ∨ d≠0:=by
    by_contra! L
    apply N
    funext x
    have V:=calcD (x-u)
    rw [add_sub_cancel,delta,L.1,L.2] at V
    exact (sub_eq_zero.mp (by simpa using V:B x-A x=0)).symm
  have lift {x y t:ZMod p} (W:hits c d x y t):Cross A B (u+x) (u+y):=by
    refine ⟨fun Z=>W.1 (add_left_cancel Z),?_,u+t,?_⟩
    · intro Z
      have B₁:=calcD x
      rw [Z,sub_self] at B₁
      exact W.2.1 ((mul_eq_zero.mp B₁.symm).resolve_left P)
    have V:=calcD t
    rw [H] at V
    rw [H,H]
    linear_combination (y-x)*V+a*(y-x)*W.2.2
  obtain ⟨x,y,z,t₀,t₁,t₂,U,V,W⟩:=T c d R L
  exact ⟨_,_,_,lift U,lift V,lift W⟩

#print axioms triangles

end Torus.Projection.Box.Copies.Secant
