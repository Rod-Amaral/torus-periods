import TorusFiveArborOffsetColumns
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

def Order (p:ℕ) (w:ℕ→ℤ) (x y b g:ℕ):Prop:=
  Exact p b ((y:ℤ)-x) ∧ Exact p (b+g+1) (p*w y-p*w x)

def Pattern (p a k d:ℕ) (z w:ℕ→ℤ) (x y l b h g:ℕ):Prop:=
  b+h<a ∧ g≤d ∧ Order p w x y b g ∧ Order p w x l b g ∧ Order p w y l (b+h) g ∧
  Rounded p k (Sums.units p h (count p a k g z x (w x)))
    (count p a k g z y (w y)) (count p a k g z l (w l))

def Witness (p a k d:ℕ) (z w:ℕ→ℤ):Prop:=
  ∃x<p^a,∃y<p^a,∃l<p^a,∃b h g,Pattern p a k d z w x y l b h g

omit [Fact p.Prime] in
theorem Order.gap (X:b<a) (U:Order p w x.val y.val b d):
    Gap p a (d+1) (graph p a w x) (graph p a w y):=by
  refine ⟨b,X,U.1.1,?_⟩
  rw [←add_assoc]
  exact U.2.2

omit [Fact p.Prime] in
theorem not_same (Q:x≠y):¬(p:ℤ)^a∣(y.val:ℤ)-x.val:=
  fun V=>Q (Fin.ext ((mod_nat.mp V).eq_of_lt_of_lt x.isLt y.isLt))

theorem shaped (S:Short p a (d+1) w) (V:Lip p w)
    (ij:x≠y) (jl:y≠l₁)
    (P:Line (p^a) (p^(a+(d+1))) (graph p a w x) (graph p a w y) (graph p a w l₁))
    (Q:Tie p (graph p a w x) (graph p a w y) (graph p a w l₁)):
    ∃b h g,b+h<a ∧ g≤d ∧ Order p w x.val y.val b g ∧ Order p w x.val l₁.val b g ∧
      Order p w y.val l₁.val (b+h) g:=by
  have B:=(fast ij).mpr (S _ x.isLt _ y.isLt)
  have C:=(fast jl).mpr (S _ y.isLt _ l₁.isLt)
  obtain ⟨e,h,X,Y⟩:=Fan.Offset.orders B C Q
  obtain ⟨b,J,I⟩:=order_below (not_same ij)
  have R:e+h<a+(d+1):=by
    obtain ⟨t,W,_,N⟩:=C
    exact lt_of_not_ge (fun K=>N ((pow_dvd_pow _ (by omega:t+(d+1)+1≤e+h)).trans Y.1))
  obtain ⟨D,F,G,U⟩:=columns P B Q X Y R I (not_same jl)
  have L:b+1≤e:=by
    by_contra! T
    apply X.2
    change (p:ℤ)^(e+1)∣p*w y.val-p*w x.val
    rw [←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega:e≤b)).trans (V I.1))
  have M:e≤b+d+1:=by
    by_contra! T
    apply S _ x.isLt _ y.isLt _ J I
    have K:=(pow_dvd_pow (p:ℤ) (show (b+(d+1))+1≤e by omega)).trans X.1
    simpa only [Rows.graph,Tree.pt,←mul_sub,pow_succ' (p:ℤ) (b+(d+1)),
          Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)] using K
  refine ⟨b,h,e-b-1,D,by omega,⟨I,?_⟩,⟨G,?_⟩,⟨F,?_⟩⟩
  · rw [show b+(e-b-1)+1=e by omega];exact X
  · rw [show b+(e-b-1)+1=e by omega];exact U
  rw [show b+h+(e-b-1)+1=e+h by omega];exact Y

#print axioms shaped

end Shapes

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
