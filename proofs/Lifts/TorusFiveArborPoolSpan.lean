import TorusFiveArborRadixCost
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

def Fits (p k h:ℕ) (E:Finset ι) (L:ι→ℤ):Prop:=
  ∃U V:ι→ℤ,Clear p k U V E ∧ ∀i∈E,U i≡L i [ZMOD (p:ℤ)^(h+1)]

structure Span (p a b d:ℕ) (A B:Point) (F:ι→Point) (E:Finset ι) (L:ι→ℤ):Prop where
  col:(p:ℤ)^b∣B.1-A.1
  row:Exact p (b+d) (B.2-A.2)
  horizontal:∀i∈E,(F i).1-A.1≡L i*(B.1-A.1) [ZMOD (p:ℤ)^a]
  vertical:∀i∈E,(F i).2-A.2≡L i*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)]

theorem Span.fits (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) F) (R:∀i∈E,∀j∈E,∀l∈E,Line r s (F i) (F j) (F l))
    (S:Span p a b d A B F E L) (D:b+h<a):Fits p k h E L:=by
  have P (i:ι) (I:i∈E):Site p a h n A B (F i) (L i):=
    site ⟨b,by omega,S.col,S.row.2⟩ S.row (by omega) (S.horizontal _ I)
      (S.vertical _ I) ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩ n
  have avail (i:ι):∃x y:ℤ,i∈E → Coord p a n A B (F i) x y ∧ x≡L i [ZMOD (p:ℤ)^(h+1)]:=by
    by_cases Z:i∈E
    · obtain ⟨x,y,Q⟩:=P _ Z
      exact ⟨x,y,fun _=>Q⟩
    exact ⟨0,0,fun Y=>False.elim (Z Y)⟩
  choose x y Q using avail
  refine ⟨x,y,?_,fun i I=>(Q i I).2⟩
  intro i X j Y l Z ij il jl t c B₁ B₂ B₃
  apply H _ _ _ ij il jl
  exact (Torus.split ((co.pow_right (a+k)).mul_right (co.pow_right n)) _ _ _).mpr
    ⟨R i X j Y l Z,combine (fun _ T=>(Q _ T).1) X Y Z B₁ B₂ B₃⟩

#print axioms Span.fits

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
