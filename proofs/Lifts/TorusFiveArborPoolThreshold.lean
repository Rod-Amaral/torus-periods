import TorusFiveArborPoolMinimum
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

theorem full_side (Q:Fits p k e E L) (A:I⊆E) (B:J⊆E) (C:Single p L I X)
    (F:Apart p L J I) (Y:J.Nonempty) (K:2≤k)
    (D:2*p^k+2<I.card+J.card+boundary p k):demand p k e I L X≤1:=by
  have U:=Q.small A B Y F.flip
  obtain ⟨U₀,V,H,R⟩:=Q
  have T (i:ι) (W:i∈E):U₀ i≡L i [ZMOD p]:=
    (R _ W).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero e))
  have N:Single p U₀ I X:=fun _ W=>(T _ (A W)).trans (C _ W)
  have Z:Apart p U₀ J I:=by
    intro j Y i W V
    exact F _ Y _ W (((T _ (B Y)).sub (T _ (A W))).dvd_iff.mp V)
  exact (C.take e).packing.mpr
    ⟨V,(compulsory H A B N Z K U D).take (fun _ W=>R _ (A W))⟩

theorem criterion (K:2≤k) (M:2*p^k+2<E.card+boundary p k)
    (U:i∈E) (V:j∈E) (N:¬L i≡L j [ZMOD p]):
    Fits p k e E L ↔ Packed p k e E L (L i) (L j):=by
  refine ⟨?_,Packed.fits N⟩
  intro Q
  have W:=twice (p:=p) K
  have X:=cover Q (by omega) U V N
  have R:=congrArg Finset.card X
  rw [card_union_of_disjoint (fiber_disjoint N)] at R
  have T:=Single.apart (L:=L) (fiber_single (E:=E)) (fiber_single (E:=E)) N
  refine ⟨X,full_side Q fiber_sub fiber_sub fiber_single T.flip ⟨_,fiber_mem p V L⟩
    K (by omega),full_side Q fiber_sub fiber_sub fiber_single T ⟨_,fiber_mem p U L⟩
      K (by omega)⟩

theorem projected (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) F) (R:∀i∈E,∀j∈E,∀l∈E,Line r s (F i) (F j) (F l))
    (W:Span p a b d A B F E L) (D:b+e<a)
    (K:2≤k) (M:2*p^k+2<E.card+boundary p k) (U:i∈E) (V:j∈E) (N:¬L i≡L j [ZMOD p]):
    Packed p k e E L (L i) (L j):=
  (criterion K M U V N).mp (W.fits co H R D)

#print axioms criterion
#print axioms projected

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
