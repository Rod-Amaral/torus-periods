import TorusFiveArborPoolCover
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

def Packed (p k e:ℕ) [Fact p.Prime] (E:Finset ι) (L:ι→ℤ) (X Y:ℤ):Prop:=
  E=fiber p E L X ∪ fiber p E L Y ∧
  demand p k e (fiber p E L X) L X≤1 ∧ demand p k e (fiber p E L Y) L Y≤1

theorem Packed.fits (N:¬X≡Y [ZMOD p]) (T:Packed p k e E L X Y):Fits p k e E L:=by
  conv => arg 4;rw [T.1]
  exact design fiber_single fiber_single (fiber_disjoint N) T.2.1 T.2.2

theorem dense_iff (K:0<k) (M:3*p^k<2*E.card) (B:2*p^k<E.card+p)
    (U:i∈E) (V:j∈E) (N:¬L i≡L j [ZMOD p]):
    Fits p k e E L ↔ Packed p k e E L (L i) (L j):=by
  refine ⟨?_,Packed.fits N⟩
  intro Q
  have P:=cover Q M U V N
  refine ⟨P,?_⟩
  have F:=outside Q U
  have G:=outside Q V
  have R: Fits p k e (fiber p E L (L i)∪fiber p E L (L j)) L:=by rw [←P];exact Q
  exact (two fiber_single fiber_single N K (by omega) (by omega)).mp R

theorem dense (K:2≤k) (B:2*p^k<E.card+p)
    (U:i∈E) (V:j∈E) (N:¬L i≡L j [ZMOD p]):
    Fits p k e E L ↔ Packed p k e E L (L i) (L j):=by
  have T:2*p≤p^k:=by
    have H:=Nat.mul_le_mul_right p (Fact.out:p.Prime).two_le
    rw [←pow_two] at H
    exact H.trans (Nat.pow_le_pow_right (Fact.out:p.Prime).pos K)
  exact dense_iff (by omega) (by omega) B U V N

theorem projected (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) F) (R:∀i∈E,∀j∈E,∀l∈E,Line r s (F i) (F j) (F l))
    (S:Span p a b d A B F E L) (D:b+e<a)
    (K:2≤k) (M:2*p^k<E.card+p) (U:i∈E) (V:j∈E) (N:¬L i≡L j [ZMOD p]):
    Packed p k e E L (L i) (L j):=
  (dense K M U V N).mp (S.fits co H R D)

#print axioms dense
#print axioms projected

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
