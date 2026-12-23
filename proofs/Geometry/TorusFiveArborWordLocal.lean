import TorusFiveArborWordPeriod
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

open Fan Torus.Compression.Sums

def Excess (p a k d:ℕ) (z w:ℕ→ℤ) (x y l:ℕ):Prop:=
  ∃h≤d,Fast p a (h+1) w x y ∧
    ¬Rounded p k (count p a k h z x (w x)) (count p a k h z y (w y))
      (count p a k h z l (w l))

structure Pass (p a k d:ℕ) (z w:ℕ→ℤ):Prop where
  short:Short p a (d+1) w
  get:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u
  edge:∀x<p^a,∀y<p^a,x≠y → x≡y [MOD p] → Safe p a k d z w x y
  tri:∀x<p^a,∀y<p^a,∀l<p^a,x≠y → x≠l → y≠l →
    Safe p a k d z w x y ∨ Safe p a k d z w y l ∨ Safe p a k d z w l x ∨
    Excess p a k d z w x y l

theorem Excess.good {l:Fin (p^a)}
    (M:∀i:Fin (p^a),w i.val=z (index i (σ₀ i))) (N:x≠y)
    (Q:Excess p a k d z w x.val y.val l.val):
    Crowded p a k (d+1) (points (k:=k) z) (row z σ₀) x y l:=by
  obtain ⟨h,J,G,T⟩:=Q
  rw [M x,M y,M l] at T
  exact ⟨h+1,by omega,matchGap ((fast N).mpr G) M,fun U=>T
    (U.less (copyCount _ _) (copyCount _ _) (copyCount _ _))⟩

theorem Enough.pass (U:Enough p a k d z w):Pass p a k d z w:=by
  refine ⟨U.short,U.get,U.edge,?_⟩
  intro i X j Y l Z ij il jl
  apply (U.tri i X j Y l Z ij il jl).imp id
  apply Or.imp id
  apply Or.imp id
  rintro ⟨h,J,G,T⟩
  exact ⟨h,J,G,fun V=>T.not_ge V.total⟩

#print axioms Excess.good
#print axioms Enough.pass

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
