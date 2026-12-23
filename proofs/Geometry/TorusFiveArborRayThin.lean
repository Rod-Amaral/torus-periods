import TorusFiveArborRay729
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

def Thin (p a k d:ℕ) (z w:ℕ→ℤ) (x y:ℕ):Prop:=
  ∀h≤d,Fast p a (h+1) w x y →
    count p a k h z x (w x)+count p a k h z y (w y)≤p^k

def Dispersed (p a k d:ℕ) (z w:ℕ→ℤ):Prop:=
  (∃x<p^a,∃y<p^a,x≠y ∧ x≡y [MOD p] ∧ Thin p a k d z w x y) ∨
  (∃x<p^a,∃y<p^a,∃l<p^a,x≠y ∧ x≠l ∧ y≠l ∧
    Thin p a k d z w x y ∧ Thin p a k d z w y l ∧ Thin p a k d z w l x)

theorem disperse (ha:0<a) (H:Feasible p (a+k) n z)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u)
    (S:Short p a (d+1) w) (N:¬Block p a (a+(d+1))):Dispersed p a k d z w:=by
  by_contra Z
  have K {x y:ℕ} (T:¬Safe p a k d z w x y):Thin p a k d z w x y:=
    fun h L F=>le_of_not_gt (fun U=>T ⟨h,L,F,U⟩)
  apply N
  apply Check.block (w:=w) ha H
  refine ⟨S,Q,?_,?_⟩
  · intro x X y Y xy P
    by_contra T
    exact Z (.inl ⟨x,X,y,Y,xy,P,K T⟩)
  intro x X y Y l L xy xl yl
  by_contra! T
  exact Z (.inr ⟨x,X,y,Y,l,L,xy,xl,yl,K T.1,K T.2.1,K T.2.2⟩)

theorem odd (hp:2<p) (ha:0<a) (H:Feasible p (a+k) n z)
    (Q:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u)
    (S:Short p a (d+1) w) (small:d<a):Dispersed p a k d z w:=by
  apply disperse ha H Q S
  rintro ⟨b,B,v,V,T⟩
  have R:b=d:=by omega
  subst b
  have K:=prefixCost hp ha V T
  omega

theorem ternary (ha:3≤a) (H:Feasible 3 (a+k) n z)
    (Q:∀x<3^a,∃u<3^(a+k),x≡u [MOD 3^a] ∧ w x=z u)
    (S:Short 3 a (d+1) w) (small:d≤a):Dispersed 3 a k d z w:=by
  apply disperse (by omega) H Q S
  rintro ⟨b,B,v,V,T⟩
  have R:b=d:=by omega
  subst b
  have K:=ternaryPrefix ha V T
  omega

theorem failure729 (H:Feasible 3 6 14 z)
    (Q:∀x<243,∃u<729,x≡u [MOD 243] ∧ w x=z u)
    (S:Short 3 5 7 w)
    (N:¬∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0):
    Dispersed 3 5 1 6 z w:=
  disperse (by decide) H Q S (mt (block_iff (d:=6)).mp N)

#print axioms odd
#print axioms ternary
#print axioms failure729

end Local

end Rays

end Majority

end Pivot

end Torus.Compression
