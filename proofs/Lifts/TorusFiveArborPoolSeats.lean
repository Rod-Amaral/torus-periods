import TorusFiveArborPoolTwo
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

namespace Threshold
variable {S:Finset ι} {c:ℕ}

noncomputable def seats (p e:ℕ) [Fact p.Prime] (E:Finset ι) (L:ι→ℤ) (X:ℤ):ℕ:=
  ∑u:ZMod p,Sums.units p 1
    (Torus.Branch.child p (fiber p E L X) (drop p X (head p e L)) u).card

theorem square (T:2*p^2+2<E.card+2*p) (U:i∈E) (V:j∈E)
    (N:¬L i≡L j [ZMOD p]):
    Fits p 2 e E L ↔ E=fiber p E L (L i)∪fiber p E L (L j) ∧
      seats p e E L (L i)≤p ∧ seats p e E L (L j)≤p:=by
  have B:boundary p 2=2*p:=by norm_num [boundary];ring
  rw [criterion (by decide) (by rwa [B]) U V N,Packed,demand,demand,
    Packing.Profile.two,Packing.Profile.two]
  rfl

theorem fifteen (T:15≤E.card) (U:i∈E) (V:j∈E) (N:¬L i≡L j [ZMOD 3]):
    Fits 3 2 e E L ↔ E=fiber 3 E L (L i)∪fiber 3 E L (L j) ∧
      seats 3 e E L (L i)≤3 ∧ seats 3 e E L (L j)≤3:=
  square (by norm_num;omega) U V N

theorem fourteen :
    ∃E:Finset (ℕ×ℕ),E.card=14 ∧ (0,0)∈E ∧ (1,1)∈E ∧
    Fits 3 2 1 E Example.addr ∧ ¬Packed 3 2 1 E Example.addr 0 1:=by
  obtain ⟨E,M,U,V,_,H,Q⟩:=Example.sharp (k:=2) le_rfl 3
  norm_num [boundary] at M
  refine ⟨E,by omega,U,V,H,?_⟩
  simpa [Example.addr] using Q

#print axioms square
#print axioms fifteen
#print axioms fourteen

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
