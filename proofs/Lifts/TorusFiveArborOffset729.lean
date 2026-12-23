import TorusFiveArborOffsetCount
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Local
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

namespace Shapes
open Torus.Compression.Sums Fan.Offset
variable {x₀ y₀ l₀:ℕ} {l₁:Fin (p^a)}

def Narrow (a d:ℕ) (z w:ℕ→ℤ):Prop:=
  ∃x<3^a,∃y<3^a,∃l<3^a,∃b h g,
    Pattern 3 a 2 d z w x y l b h g ∧ 0<h ∧ 2≤g ∧
    count 3 a 2 g z y (w y)+count 3 a 2 g z l (w l)≤9 ∧
    (h=1 → count 3 a 2 g z x (w x)≤6 ∧ count 3 a 2 g z y (w y)=4 ∧
      count 3 a 2 g z l (w l)=4)

theorem nine (ha:3≤a) (H:Feasible 3 (a+2) n z)
    (Q:∀x<3^a,∃u<3^(a+2),x≡u [MOD 3^a] ∧ w x=z u)
    (S:Short 3 a (d+1) w) (small:d≤a)
    (M:∀x<3^a,4≤count 3 a 2 d z x (w x)):Narrow a d z w:=by
  obtain ⟨x,X,y,Y,l,L,b,h,g,T⟩:=ternary ha H Q S small
  have K (x:ℕ) (I:x<3^a):4≤count 3 a 2 g z x (w x):=
    (M x I).trans (fewer T.2.1 _ _)
  obtain ⟨U,B,C⟩:=facts (K _ X) (K _ Y) (K _ L) T.2.2.2.2.2
  refine ⟨x,X,y,Y,l,L,b,h,g,T,U,?_,B,C⟩
  by_contra! R
  have V:=K _ Y
  have W:=K _ L
  rw [counted (k:=1) H.lip (by omega)] at V W
  rw [counted (k:=1) H.lip (by omega),counted (k:=1) H.lip (by omega)] at B
  omega

theorem at729 (H:Feasible 3 6 14 z) (S:Short 3 4 5 w)
    (Q:∀x<81,∃u<729,x≡u [MOD 81] ∧ w x=z u)
    (M:∀x<81,4≤count 3 4 2 4 z x (w x)):Narrow 4 4 z w:=
  nine (by decide) H Q S le_rfl M

theorem final729 (H:Feasible 3 6 14 z) (S:Short 3 5 7 w)
    (Q:∀x<243,∃u<729,x≡u [MOD 243] ∧ w x=z u)
    (Z:¬Witness 3 5 1 6 z w):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  have B:=block (a:=5) (k:=1) (d:=6) H S Q Z
  obtain ⟨_,V,_,T⟩:=(block_iff (d:=6)).mp B
  exact shorter729 V T

#print axioms nine
#print axioms at729
#print axioms final729

end Shapes

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
