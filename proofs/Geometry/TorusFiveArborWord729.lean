import TorusFiveArborWordThird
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

open Torus.Compression.Sums

omit [Fact p.Prime] in
theorem fraction {b:ℕ} (C:oversize p k b) (S:Short p a (d+1) w)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u)
    (M:∀x<p^a,b≤count p a k d z x (w x))
    (E:∀x<p^a,∀y<p^a,x≠y → x≡y [MOD p] → Safe p a k d z w x y):
    Pass p a k d z w:=by
  refine ⟨S,Q,E,?_⟩
  intro i X j Y l Z _ _ _
  exact .inr (.inr (.inr ⟨d,le_rfl,S _ X _ Y,C.excludes (M _ X) (M _ Y) (M _ Z)⟩))

theorem thirdBlock (ha:0<a) (H:Feasible 3 (a+(k+1)) n z)
    (S:Short 3 a (d+1) w) (Q:∀x<3^a,∃u<3^(a+(k+1)),x≡u [MOD 3^a] ∧ w x=z u)
    (M:∀x<3^a,3^k<count 3 a (k+1) d z x (w x))
    (E:∀x<3^a,∀y<3^a,x≠y → x≡y [MOD 3] → Safe 3 a (k+1) d z w x y):
    Block 3 a (a+(d+1)):=(fraction (thirds k) S Q M E).block ha H

theorem thirdPair (ha:3≤a) (H:Feasible 3 (a+(k+1)) n z)
    (S:Short 3 a (d+1) w) (Q:∀x<3^a,∃u<3^(a+(k+1)),x≡u [MOD 3^a] ∧ w x=z u)
    (M:∀x<3^a,3^k<count 3 a (k+1) d z x (w x)) (U:d≤a):
    ∃x<3^a,∃y<3^a,x≠y ∧ x≡y [MOD 3] ∧ Thin 3 a (k+1) d z w x y:=by
  by_contra Z
  have E:∀x<3^a,∀y<3^a,x≠y → x≡y [MOD 3] → Safe 3 a (k+1) d z w x y:=by
    intro x X y Y xy P
    by_contra T
    exact Z ⟨x,X,y,Y,xy,P,fun h L F=>le_of_not_gt (fun V=>T ⟨h,L,F,V⟩)⟩
  obtain ⟨b,B,v,V,T⟩:=thirdBlock (by omega) H S Q M E
  have R:b=d:=by omega
  subst b
  have K:=ternaryPrefix ha V T
  omega

theorem four729 (H:Feasible 3 6 14 z) (S:Short 3 4 5 w)
    (Q:∀x<81,∃u<729,x≡u [MOD 81] ∧ w x=z u)
    (M:∀x<81,4≤count 3 4 2 4 z x (w x)):
    ∃x<81,∃y<81,x≠y ∧ x≡y [MOD 3] ∧ Thin 3 4 2 4 z w x y ∧
      count 3 4 2 4 z x (w x)+count 3 4 2 4 z y (w y)≤9:=by
  obtain ⟨x,X,y,Y,N,P,T⟩:=thirdPair (a:=4) (k:=1) (d:=4) (by decide) H S Q M le_rfl
  exact ⟨x,X,y,Y,N,P,T,T 4 le_rfl (S _ X _ Y)⟩

#print axioms thirdBlock
#print axioms thirdPair
#print axioms four729

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
