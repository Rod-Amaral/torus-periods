import TorusFiveArborViewDigit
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

namespace Digit
open Torus.Decomposition
variable {F G B₀ B₁ X₀ Y₀:ℕ→ZMod p} {q:ZMod p} {P₀:Finset ℕ}

def Spread (P:Finset ℕ) (F:ℕ→ZMod p):Prop:=∀x∈P,∀y∈P,x≠y → F x≠F y

def axis (X₀ F:ℕ→ZMod p) (q:ZMod p) (x:ℕ):ZMod p:=F x-q*X₀ x

def Arcs (P:Finset ℕ) (X₀ F:ℕ→ZMod p):Prop:=
  ∀x∈P,∀y∈P,∀o∈P,x≠y → x≠o → y≠o → ∀q:ZMod p,
    axis X₀ F q x=axis X₀ F q y → axis X₀ F q x≠axis X₀ F q o

def external (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) (q:ZMod p):Prop:=
  ∃S:ℤ,Outer p a d z x S ∧ (S:ZMod p)=q

structure Board (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) (F:ℕ→ZMod p):Prop where
  clear : Spread (members p a d z x) F
  safe : Arcs (members p a d z x) (first p a) F
  avoid : ∀q,external p a d z x q → Spread (members p a d z x) (axis (first p a) F q)
  copy : ∀q∈views p a d z x,∀i∈members p a d z x,∃j∈members p a d z x,
    axis (first p a) (last p a d z) q j=axis (first p a) F q i

omit [Fact p.Prime] in
theorem active (V:Bundle p a d z x y) (A:Active p a d z y S):Active p a d z x S:=by
  obtain ⟨i,X,j,Y,I,J,K,M,N⟩:=A
  exact ⟨_,X,_,Y,fun L=>I (V.1.symm.next L),fun L=>J (V.1.symm.next L),
    K,(V.meet _).next M,(V.meet _).next N⟩

theorem outer_of_mem (D:q∈views p a d z x):external p a d z x q:=by
  obtain ⟨S,A,B⟩:=(mem_filter.mp D).2
  exact ⟨S,A.outer,B⟩

theorem axis_eq (V:Bundle p a d z x y):
    Meet p d (a+1+d) z S x y ↔
      axis (first p a) (last p a d z) (S:ZMod p) x=axis (first p a) (last p a d z) (S:ZMod p) y:=by
  rw [meet V,axis,axis]
  constructor <;>intro L <;>linear_combination -L

theorem echo_eq (P:Low p a d z w) (X:x<p^(a+1)) (Y:y<p^(a+1)) (V:Bundle p a d z x y):
    Echo p a d z w x S y ↔
      axis (first p a) (last p a d z) (S:ZMod p) y=axis (first p a) (last p a d w) (S:ZMod p) x:=by
  have K:=bridge (S:=S) V.1 (Int.modEq_iff_dvd.mp ((P _ X).trans V.2))
  rw [Echo,K,axis,axis,last,last,first,first]
  constructor
  · intro E
    linear_combination E.2.2
  intro E
  exact ⟨Y,V,by linear_combination E⟩

omit [Fact p.Prime] in
theorem mem_next (I:y∈members p a d z x) (Z:o<p^(a+1)) (V:Bundle p a d z y o):
    o∈members p a d z x:=member.mpr ⟨Z,(member.mp I).2.reverse.past V⟩

omit [Fact p.Prime] in
theorem together (I:y∈members p a d z x) (J:o∈members p a d z x):Bundle p a d z y o:=
  (member.mp I).2.past (member.mp J).2

theorem distinct : Spread (members p a d z x) (first p a):=by
  intro i I j J N
  exact first_ne (member.mp I).1 (member.mp J).1 N (together I J).1

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
