import TorusFiveArborViewSplit
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

def Active (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ) (S:ℤ):Prop:=
  ∃y<p^(a+1),∃o<p^(a+1),¬Same p a x y ∧ ¬Same p a x o ∧ ¬Same p a y o ∧
    Meet p d (a+d) z S x y ∧ Meet p d (a+d) z S x o

def Echo (p a d:ℕ) (z w:ℕ→ℤ) (x:ℕ) (S:ℤ) (u:ℕ):Prop:=
  u<p^(a+1) ∧ Bundle p a d z x u ∧
    z u-w x≡(p:ℤ)^d*S*((u:ℤ)-x) [ZMOD (p:ℤ)^(a+1+d)]

def Trace (p a d:ℕ) (z w:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀S:ℤ,Active p a d z x S → ∃u,Echo p a d z w x S u

omit [Fact p.Prime] in
theorem Active.outer (A:Active p a d z x S):Outer p a d z x S:=by
  obtain ⟨y,Y,_,_,U,_,_,M,_⟩:=A
  exact ⟨y,Y,U,M⟩

omit [Fact p.Prime] in
theorem Echo.move (A:Echo p a d z w x S u) (B:R≡S [ZMOD (p:ℤ)]):
    Echo p a d z w x R u:=⟨A.1,A.2.1,A.2.2.trans (slope_change A.2.1.1 B.symm)⟩

omit [Fact p.Prime] in
theorem Echo.join (A:Echo p a d z w x S u) (B:Echo p a d z w y S v)
    (M:Meet p d (a+1+d) w S x y):Meet p d (a+1+d) z S u v:=by
  have E:=Int.ModEq.add (B.2.2.sub A.2.2) M
  rw [←mul_sub,←mul_add] at E
  unfold Meet
  convert E using 1 <;>ring

omit [Fact p.Prime] in
theorem Echo.far (A:Echo p a d z w x S u) (B:Echo p a d z w y S v)
    (I:¬Same p a x y):¬Same p a u v:=fun T=>I (A.2.1.1.next (T.next B.2.1.1.symm))

omit [Fact p.Prime] in
theorem Trace.across (C:Trace p a d z w) (P:Low p a d z w) (H:Across p a d z):
    Across p a d w:=by
  intro x X y Y o Z I J K S M N
  have A:=P.base X Y M
  have B:=P.base X Z N
  have D:=A.swap.next B
  obtain ⟨u,U⟩:=C x X S ⟨_,Y,_,Z,I,J,K,A,B⟩
  obtain ⟨v,V⟩:=C y Y S ⟨_,Z,_,X,K,mt Same.symm I,mt Same.symm J,D,A.swap⟩
  obtain ⟨t,T⟩:=C o Z S ⟨_,X,_,Y,mt Same.symm J,mt Same.symm K,I,B.swap,D.swap⟩
  exact H _ U.1 _ V.1 _ T.1 (U.far V I) (U.far T J) (V.far T K) S (U.join V M) (U.join T N)

theorem Trace.criterion (C:Trace p a d z w) (P:Low p a d z w)
    (H:Feasible p (a+1) (a+1+(d+1)) z) (L:Lip p w):
    Feasible p (a+1) (a+1+(d+1)) w ↔ Local p a d w ∧ Avoid p a d z w:=by
  have B:Low p a d z z:=fun _ _=>Int.ModEq.refl _
  rw [split P H L]
  exact ⟨fun ⟨A,V,_⟩=>⟨A,V⟩,fun ⟨A,V⟩=>⟨A,V,C.across P (checks B H).2.2⟩⟩

end View

end Switch

end Torus.Compression.Repair.Prune
