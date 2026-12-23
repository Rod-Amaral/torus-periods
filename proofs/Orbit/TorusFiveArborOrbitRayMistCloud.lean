import TorusFiveArborOrbitRayMist
namespace Torus.Duplex.Ridge.Mist
open Tide Peel
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}

variable {X Y:ZMod q→ZMod q} {U V:Finset (ZMod q)} {t l:ZMod q}


def plane (X:F→F) (a b c:F) (x:F):F:=(X x-b*x-c)/a

def listOf (X:F→F) (U:Finset F):Finset (G q):=
  U.image (fun x=>ray x (X x))

structure Cloud (X:F→F) (U:Finset F):Prop where
  unbent:Unbent X U
  clear:∀x∈U,x^2≠X x

theorem normalized (A:a≠0) (X:F→F) (b c x:F):
    a*plane X a b c x=X x-b*x-c:=by
  unfold plane
  field_simp

theorem normalize (L:Unbent X U) (C:∀x∈U,X x≠Y x) (A:a≠0)
    (E:∀x,Y x=a*x^2+b*x+c):Cloud (plane X a b c) U:=by
  constructor
  · intro x I y J z P u v w D
    apply L x I y J z P u v w
    simp only [det] at D ⊢
    linear_combination a*D+(y-z)*(normalized A X b c x)
      +(z-x)*(normalized A X b c y)+(x-y)*(normalized A X b c z)
  intro x I N
  apply C x I
  rw [E,N]
  linear_combination -(normalized A X b c x)

theorem Cloud.card (L:Cloud X U):(listOf X U).card=U.card:=by
  apply card_image_of_injOn
  intro x I y J E
  have H:=congrArg (fun g=>act g none) E
  change act (ray x (X x)) none=act (ray y (X y)) none at H
  rwa [ray_top (L.clear x I),ray_top (L.clear y J),Option.some.injEq] at H

theorem Cloud.line (L:Cloud X U) (N:c≠0) (M:V⊆U)
    (E:∀x∈V,c*X x=a*x+b):V.card≤2:=by
  by_contra! R
  obtain ⟨x,I⟩:=card_pos.mp (by omega:0<V.card)
  have Z:1<(V.erase x).card:=by rw [card_erase_of_mem I];omega
  obtain ⟨y,Y,z,Z,N₀⟩:=one_lt_card.mp Z
  obtain ⟨A,J⟩:=mem_erase.mp Y
  obtain ⟨B,K⟩:=mem_erase.mp Z
  apply L.unbent x (M I) y (M J) z (M K) A.symm B.symm N₀
  apply mul_left_cancel₀ N
  simp only [det]
  linear_combination (z-y)*(E x I)+(x-z)*(E y J)+(y-x)*(E z K)

end
end Torus.Duplex.Ridge.Mist
