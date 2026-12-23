import TorusFiveArborPoolClose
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

omit [Fact p.Prime] in
theorem Cluster.apart (A:Cluster p k e E I L X) (B:Cluster p k e E J L Y)
    (Q:¬X≡Y [ZMOD p]):Apart p L I J:=by
  intro i U j V P
  apply Q
  apply ((A.fixed _ U).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero e))).symm.trans
  apply Int.ModEq.trans _ ((B.fixed _ V).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero e)))
  exact (Int.modEq_iff_dvd.mpr P).symm

theorem Fits.friend (H:Fits p k e E L) (M:5≤p^k)
    (A:Cluster p k e E I L X) (B:Cluster p k e E J L Y)
    (C:Cluster p k e E K L Z) (D:Cluster p k e E T L W)
    (BC:Disjoint J K) (BD:Disjoint J T) (CD:Disjoint K T):
    X≡Y [ZMOD p] ∨ X≡Z [ZMOD p] ∨ X≡W [ZMOD p]:=by
  by_contra! R
  have P:Apart p L I (J∪(K∪T)):=by
    intro i U j V
    rcases mem_union.mp V with V|V
    · exact A.apart B R.1 _ U _ V
    rcases mem_union.mp V with V|V
    · exact A.apart C R.2.1 _ U _ V
    exact A.apart D R.2.2 _ U _ V
  have U:=H.small (union_subset B.subset (union_subset C.subset D.subset))
    A.subset (A.nonempty M) P.flip
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨BC,BD⟩),
    card_union_of_disjoint CD] at U
  have:=B.large
  have:=C.large
  have:=D.large
  omega

theorem Fits.together (H:Fits p k e E L) (P:Odd p) (M:5≤p^k)
    (A:Cluster p k e E I L X) (B:Cluster p k e E J L Y)
    (C:Cluster p k e E K L Z) (D:Cluster p k e E T L W)
    (CD:Disjoint K T) (AB:X≡Y [ZMOD p]) (AC:¬X≡Z [ZMOD p]) (AD:¬X≡W [ZMOD p]):
    X≡Y [ZMOD (p:ℤ)^min k (e+1)]:=by
  apply H.close P M (union_subset C.subset D.subset) A B _ _ AB
  · rw [card_union_of_disjoint CD]
    have:=C.large
    have:=D.large
    omega
  intro i U
  rcases mem_union.mp U with U|U
  · exact C.low (fun V=>AC V.symm) i U
  exact D.low (fun V=>AD V.symm) i U

#print axioms Fits.friend
#print axioms Fits.together

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
