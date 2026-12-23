import TorusFiveArborPoolPacking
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

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

namespace Pool
variable {L:ι→ℤ} {T:Finset ι}

namespace Full
variable {F₁₁:ι→ℤ} {R₁:Finset ι}

omit [Fact p.Prime] in
theorem Safe.one (S:Safe p k I L G) (A:∀i∈I,G i=F₀ i)
    (B:i∈I) (C:j∈I) (D:i≠j) (Q:On p k L F₀ i X Y) (R:On p k L F₀ j X Y):False:=by
  apply S i B j C D X
  rw [Meet,A i B,A j C,mul_sub]
  simpa only [add_sub_add_right_eq_sub] using Int.ModEq.sub R Q

omit [Fact p.Prime] in
theorem Safe.join (S:Safe p k I L G) (T:Safe p k J L F₀) (D:Disjoint I J):
    ∃V,Clear p k L V (I∪J):=by
  let V:=fun i=>if i∈I then G i else F₀ i
  have B:∀i∈I,G i=V i:=fun i X=>by simp [V,X]
  have C:∀i∈J,F₀ i=V i:=fun i X=>by
    simp [V,show i∉I from fun N=>disjoint_left.mp D N X]
  refine ⟨V,?_⟩
  intro i X j Y l Z ij il jl t c P Q R
  rw [mem_union] at X Y Z
  rcases X with X|X
  · have U:=Y.resolve_left (fun H=>S.one B X H ij P Q)
    have W:=Z.resolve_left (fun H=>S.one B X H il P R)
    exact T.one C U W jl Q R
  have U:=Y.resolve_right (fun H=>T.one C X H ij P Q)
  have W:=Z.resolve_right (fun H=>T.one C X H il P R)
  exact S.one B U W jl Q R

noncomputable def demand (p k e:ℕ) [Fact p.Prime] (I:Finset ι) (L:ι→ℤ) (X:ℤ):ℕ:=
  Packing.need p k I (drop p X (head p e L))

theorem design (A:Single p L I X) (B:Single p L J Y) (D:Disjoint I J)
    (R:demand p k e I L X≤1) (T:demand p k e J L Y≤1):
    Fits p k e (I∪J) L:=by
  obtain ⟨_,P⟩:=(A.take e).packing.mp R
  obtain ⟨_,Q⟩:=(B.take e).packing.mp T
  obtain ⟨V,F⟩:=P.join Q D
  exact ⟨_,V,F,fun i _=>head_eq p e L i⟩

#print axioms design

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
