import TorusFiveArborAntiSize
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

variable [Fact p.Prime]

theorem example_cap (Q:1<q) (R:1<r) (G:q.Coprime r) (W:m=q*r)
    (M:2*m≤p):
    ∃f:Item m p→Point,Whole p m (m^(m+2*p)) f ∧ (support p (p^2) f).card=2*(m*p)-1:=by
  have B:1<m:=by rw [W];nlinarith
  have C:m.Coprime p:=((prime p).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have N:=(C.mul_left (C.pow_left (m+2*p)))
  have E:=N.mul_right (N.pow_right 2)
  choose f A D X Y using fun i:Item m p=>glue E (side q r i) (graph i)
  refine ⟨f,⟨N,?_,by simp [Item,Place,mul_assoc]⟩,?_⟩
  · intro i j l I J L H
    obtain ⟨K,U⟩:=(Torus.split E _ _ _).mp H
    have V:=line_congr (A i) (D i) (A j) (D j) (A l) (D l) K
    rw [pow_add] at V
    exact rule Q R G W M I J L (line_congr (X i) (Y i) (X j) (Y j) (X l) (Y l) U) V
  have K:shade p (p^2) f=shade p (p^2) (graph (m:=m) (p:=p)):=
    funext fun i=>Prod.ext (X i) (Y i)
  rw [support,K]
  exact size B M

theorem not_multiple (B:1<m):¬p∣2*(m*p)-1:=by
  have X:0<p:=(prime p).pos
  have G:p∣2*(m*p):=dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  intro H
  have E:=Nat.dvd_sub G H
  have V:1≤2*(m*p):=by nlinarith
  rw [Nat.sub_sub_self V] at E
  exact (prime p).not_dvd_one E

#print axioms example_cap

end Opposite

end Torus.Projection.Box.Copies.Secant
