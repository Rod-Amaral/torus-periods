import TorusFiveArborPoolFriend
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

theorem Fits.four (H:Fits p k e E L) (P:Odd p) (M:5≤p^k)
    (A:Cluster p k e E I L X) (B:Cluster p k e E J L Y)
    (C:Cluster p k e E K L Z) (D:Cluster p k e E T L W)
    (AC:Disjoint I K) (AD:Disjoint I T) (BC:Disjoint J K) (BD:Disjoint J T)
    (CD:Disjoint K T) (XY:¬X≡Y [ZMOD p]):
    (X≡Z [ZMOD (p:ℤ)^min k (e+1)] ∧ Y≡W [ZMOD (p:ℤ)^min k (e+1)]) ∨
    (X≡W [ZMOD (p:ℤ)^min k (e+1)] ∧ Y≡Z [ZMOD (p:ℤ)^min k (e+1)]):=by
  have U:=(H.friend M A B C D BC BD CD).resolve_left XY
  have YX:¬Y≡X [ZMOD p]:=fun N=>XY N.symm
  have V:=(H.friend M B A C D AC AD CD).resolve_left YX
  rcases U with U|U
  · have F:¬Y≡Z [ZMOD p]:=fun N=>XY (U.trans N.symm)
    have G:=V.resolve_left F
    exact .inl ⟨H.together P M A C B D BD U XY (fun N=>XY (N.trans G.symm)),
      H.together P M B D A C AC G YX F⟩
  have F:¬Y≡W [ZMOD p]:=fun N=>XY (U.trans N.symm)
  have G:=V.resolve_right F
  exact .inr ⟨H.together P M A D B C BC U XY (fun N=>XY (N.trans G.symm)),
    H.together P M B C A D AD G YX F⟩

theorem Fits.five (H:Fits p k e E L) (M:5≤p^k) {R:Finset ι}
    (A:Cluster p k e E I L X) (B:Cluster p k e E J L Y)
    (C:Cluster p k e E K L Z) (D:Cluster p k e E T L W) (G:Cluster p k e E R L U)
    (AC:Disjoint I K) (AD:Disjoint I T) (AE:Disjoint I R)
    (BC:Disjoint J K) (BD:Disjoint J T) (BE:Disjoint J R)
    (CD:Disjoint K T) (CE:Disjoint K R) (DE:Disjoint T R)
    (XY:¬X≡Y [ZMOD p]):False:=by
  have YX:¬Y≡X [ZMOD p]:=fun N=>XY N.symm
  have F:=(H.friend M A B C D BC BD CD).resolve_left XY
  have F₁:=(H.friend M A B C G BC BE CE).resolve_left XY
  have F₂:=(H.friend M A B D G BD BE DE).resolve_left XY
  have N:=(H.friend M B A C D AC AD CD).resolve_left YX
  have N₁:=(H.friend M B A C G AC AE CE).resolve_left YX
  have N₂:=(H.friend M B A D G AD AE DE).resolve_left YX
  have T {q:ℤ} (V:X≡q [ZMOD p]) (K:Y≡q [ZMOD p]):False:=XY (V.trans K.symm)
  rcases F with F|F
  · exact N₂.elim (fun R=>T (F₂.resolve_right (T (q:=U) · (N₁.resolve_left (T F)))) R)
      (fun R=>T (F₂.resolve_right (T · R)) (N.resolve_left (T F)))
  exact T (F₁.resolve_left (T · (N.resolve_right (T F)))) (N₂.resolve_left (T F))

#print axioms Fits.four
#print axioms Fits.five

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
