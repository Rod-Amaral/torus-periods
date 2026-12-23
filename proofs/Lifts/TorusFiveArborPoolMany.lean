import TorusFiveArborPoolTest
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

theorem many (P:Clear p k L G E) (A:i∈E) (B:K⊆E) (C:J⊆E)
    (AB:i∉K) (D:h≤k) (U:∀j∈K,(p:ℤ)^h∣L j-L i ∧ ∃t,Meet p k L G i j t)
    (V:∀l∈J,¬(p:ℤ)∣L l-L i) (Z:Disjoint J K):
    J.card+K.card*p^h≤p^k:=by
  have F (l:J):∃t,Meet p k L G i l.val t:=unit (V _ l.property) _ _
  choose t R using F
  have W (l:J):i≠l.val:=by
    intro T
    exact V _ l.property (by rw [←T];simp)
  have WK (j:K):i≠j.val:=fun T=>AB (T.symm ▸ j.property)
  have X (j:K):∃t,Meet p k L G i j.val t:=(U j.val j.property).2
  choose v H using X
  let y (a:K×Fin (p^h)):=v a.1+(p:ℤ)^(k-h)*a.2.val
  have M (a:K×Fin (p^h)):Meet p k L G i a.1.val (y a):=
    (H a.1).more D (U _ a.1.property).1 _
  let f:J⊕(K×Fin (p^h))→ZMod (p^k):=Sum.elim (fun l=>(t l:ZMod (p^k))) (fun a=>(y a:ZMod (p^k)))
  have diff (l:J) (a:K×Fin (p^h)):f (.inl l)≠f (.inr a):=by
    intro T
    have N:=(R l).eq (M a) P A (C l.property) (B a.1.property) (W l) (WK a.1) T
    exact disjoint_left.mp Z (N ▸ l.property) a.1.property
  have I:Function.Injective f:=by
    rintro (l|a) (m|b) T
    · exact congrArg Sum.inl (Subtype.ext ((R l).eq (R m) P A (C l.property)
        (C m.property) (W l) (W m) T))
    · exact False.elim (diff l b T)
    · exact False.elim (diff m a T.symm)
    change (y a:ZMod (p^k))=y b at T
    have E₀:a.1=b.1:=Subtype.ext ((M a).eq (M b) P A (B a.1.property)
      (B b.1.property) (WK a.1) (WK b.1) T)
    rw [ZMod.intCast_eq_intCast_iff,Int.natCast_pow] at T
    dsimp only [y] at T
    rw [E₀] at T
    exact congrArg Sum.inr (Prod.ext E₀ (unique D T))
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ZMod.card] using
    Fintype.card_le_of_injective f I

#print axioms many

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
