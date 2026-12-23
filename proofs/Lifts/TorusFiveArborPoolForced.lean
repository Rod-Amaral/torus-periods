import TorusFiveArborPoolDesign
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

theorem forced (Q:Fits p k e E L) (A:I⊆E) (B:J⊆E)
    (D:Apart p L J I) (C:Single p L I X)
    (S:∀i∈I,∀j∈I,L i≡L j [ZMOD (p:ℤ)^h]) (H:h≤k) (U:h≤e+1)
    (M:p^k<J.card+p^h):demand p k e I L X≤1:=by
  obtain ⟨F,V,P,R⟩:=Q
  apply (C.take e).packing.mpr
  refine ⟨V,Safe.take ?_ (fun _ T=>R _ (A T))⟩
  intro i W j Y T t N
  apply M.not_ge
  refine charge P (A W) (A Y) B T N H ?_ ?_ (fun Z=>D _ Z _ Y (by simp))
  · have K (x:ι) (G:x∈I):F x≡L x [ZMOD (p:ℤ)^h]:=
      (R x (A G)).of_dvd (pow_dvd_pow _ U)
    exact Int.modEq_iff_dvd.mp (((K i W).trans (S _ W _ Y)).trans (K j Y).symm)
  intro l L₀ G
  have K:=(R l (B L₀)).sub (R i (A W))
  exact D l L₀ i W ((K.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero e))).dvd_iff.mp G)

omit [Fact p.Prime] in
theorem Single.apart (A:Single p L I X) (B:Single p L J Y) (N:¬X≡Y [ZMOD p]):
    Apart p L I J:=by
  intro i U j V P
  exact N (((A _ U).symm.trans (Int.modEq_iff_dvd.mpr P).symm).trans (B _ V))

theorem near (Q:Fits p k e E L) (A:I⊆E) (B:J⊆E)
    (D:Apart p L J I) (C:Single p L I X) (K:0<k)
    (M:p^k<J.card+p):demand p k e I L X≤1:=
  forced Q A B D C (h:=1)
    (fun _ U _ V=>by rw [pow_one];exact (C _ U).trans (C _ V).symm)
    K (Nat.succ_pos _) (by rwa [pow_one])

theorem two (A:Single p L I X) (B:Single p L J Y) (N:¬X≡Y [ZMOD p])
    (K:0<k) (U:p^k<I.card+p) (V:p^k<J.card+p):
    Fits p k e (I∪J) L ↔ demand p k e I L X≤1 ∧ demand p k e J L Y≤1:=by
  have D:=A.apart B N
  constructor
  · intro R
    exact ⟨near R subset_union_left subset_union_right D.flip A K V,
      near R subset_union_right subset_union_left D B K U⟩
  exact fun H=>design A B (disjoint_left.mpr fun _ X Y=>D.disjoint X Y rfl) H.1 H.2

#print axioms forced
#print axioms two

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
