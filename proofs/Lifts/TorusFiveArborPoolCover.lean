import TorusFiveArborPoolForced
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

def fiber (p:ℕ) (E:Finset ι) (L:ι→ℤ) (X:ℤ):Finset ι:=E.filter (fun i=>L i≡X [ZMOD p])

omit [Fact p.Prime] in
theorem fiber_single :Single p L (fiber p E L X) X:=fun _ U=>(mem_filter.mp U).2

omit [Fact p.Prime] in
theorem fiber_sub :fiber p E L X⊆E:=filter_subset _ _

omit [Fact p.Prime] in
theorem fiber_disjoint (Q:¬X≡Y [ZMOD p]):Disjoint (fiber p E L X) (fiber p E L Y):=by
  rw [disjoint_left]
  exact fun _ U V=>Q ((fiber_single _ U).symm.trans (fiber_single _ V))

omit [Fact p.Prime] in
theorem fiber_mem (p:ℕ) (U:i∈E) (L:ι→ℤ):i∈fiber p E L (L i):=
  mem_filter.mpr ⟨U,Int.ModEq.refl _⟩

theorem outside (Q:Fits p k e E L) (U:i∈E):
    E.card≤p^k+(fiber p E L (L i)).card:=by
  let I:=fiber p E L (L i)
  have D:Apart p L (E\I) I:=by
    intro x A y B P
    obtain ⟨X,Y⟩:=mem_sdiff.mp A
    exact Y (mem_filter.mpr ⟨X,(Int.modEq_iff_dvd.mpr P).symm.trans (fiber_single _ B)⟩)
  have T:=Q.small sdiff_subset fiber_sub ⟨_,fiber_mem p U L⟩ D
  rw [card_sdiff_of_subset (show I⊆E from fiber_sub)] at T
  change E.card≤p^k+I.card
  omega

theorem cover (Q:Fits p k e E L) (M:3*p^k<2*E.card) (U:i∈E) (V:j∈E)
    (N:¬L i≡L j [ZMOD p]):
    E=fiber p E L (L i) ∪ fiber p E L (L j):=by
  refine le_antisymm ?_ (union_subset fiber_sub fiber_sub)
  intro x X
  by_contra Z
  have B:¬L i≡L x [ZMOD p]:=
    fun T=>Z (mem_union_left _ (mem_filter.mpr ⟨X,T.symm⟩))
  have C:¬L j≡L x [ZMOD p]:=
    fun T=>Z (mem_union_right _ (mem_filter.mpr ⟨X,T.symm⟩))
  have D:=(show (fiber p E L (L i)∪(fiber p E L (L j)∪fiber p E L (L x)))⊆E
    from union_subset fiber_sub (union_subset fiber_sub fiber_sub))
  have F:=card_le_card D
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨fiber_disjoint N,fiber_disjoint B⟩),
    card_union_of_disjoint (fiber_disjoint C)] at F
  have:=outside Q U
  have:=outside Q V
  have:=outside Q X
  omega

#print axioms cover

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
