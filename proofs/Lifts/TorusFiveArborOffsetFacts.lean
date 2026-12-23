import TorusFiveArborOffsetBlock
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

omit [Fact p.Prime] in
theorem fewer (L:h≤d) (x:ℕ) (u:ℤ):count p a k d z x u≤count p a k h z x u:=by
  apply card_le_card
  intro i X
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp X).2.of_dvd
    (pow_dvd_pow _ (Nat.add_le_add_left L _))⟩

theorem facts {A B C:ℕ} (X:4≤A) (Y:4≤B) (Z:4≤C)
    (Q:Rounded 3 2 (Sums.units 3 h A) B C):
    0<h ∧ B+C≤9 ∧ (h=1 → A≤6 ∧ B=4 ∧ C=4):=by
  have P:0<Sums.units 3 h A:=units_pos.mpr (by omega)
  have V (Q:Rounded 3 2 (Sums.units 3 h A) B C):Sums.units 3 h A+B+C≤10:=by
    obtain ⟨d,D,U⟩:=Q
    interval_cases d <;>norm_num at U <;>omega
  have L:=V Q
  have T:0<h:=by
    by_contra! R
    rw [show h=0 by omega,Sums.units] at L
    simp at L
    omega
  refine ⟨T,by omega,?_⟩
  rintro rfl
  have R:2≤Sums.units 3 1 A:=by
    have H:=units_le (p:=3) (a:=A) (h:=1) (b:=1)
    norm_num at H
    omega
  have M:=(units_le (p:=3) (a:=A) (h:=1) (b:=2)).mp (by omega)
  norm_num at M
  omega

theorem ternary (ha:3≤a) (H:Feasible 3 (a+k) n z)
    (Q:∀x<3^a,∃u<3^(a+k),x≡u [MOD 3^a] ∧ w x=z u)
    (S:Short 3 a (d+1) w) (small:d≤a):Witness 3 a k d z w:=by
  by_contra N
  obtain ⟨b,B,v,V,T⟩:=block H S Q N
  have R:b=d:=by omega
  subst b
  have K:=ternaryPrefix ha V T
  omega

theorem odd (hp:2<p) (ha:0<a) (H:Feasible p (a+k) n z)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u)
    (S:Short p a (d+1) w) (small:d<a):Witness p a k d z w:=by
  by_contra N
  obtain ⟨b,B,v,V,T⟩:=block H S Q N
  have R:b=d:=by omega
  subst b
  have K:=prefixCost hp ha V T
  omega

#print axioms facts
#print axioms ternary
#print axioms odd

end Shapes

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
