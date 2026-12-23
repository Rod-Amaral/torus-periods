import TorusFiveArborPoolSpan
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

structure Branches (p h:ℕ) (E I J K:Finset ι) (L:ι→ℤ) (W:ℤ):Prop where
  pos:0<h
  diff:Exact p h W
  fst:I⊆E
  snd:J⊆E
  thd:K⊆E
  low:Low p L I
  mid:∀j∈J,L j≡0 [ZMOD (p:ℤ)^(h+1)]
  last:∀l∈K,L l≡W [ZMOD (p:ℤ)^(h+1)]

theorem Fits.branch (H:Fits p k h E L) (S:Branches p h E I J K L W):
    ∃U V:ι→ℤ,Three p k h U V E I J K (remDigit p h W 0):=by
  obtain ⟨U,V,P,Q⟩:=H
  have B (j:ι) (Y:j∈J):(p:ℤ)^h∣U j ∧ remDigit p h (U j) 0=0:=by
    simpa [remDigit] using leading (dvd_zero ((p:ℤ)^h))
      ((Q _ (S.snd Y)).trans (S.mid _ Y))
  have C (l:ι) (Y:l∈K):(p:ℤ)^h∣U l ∧ remDigit p h (U l) 0=remDigit p h W 0:=
    leading S.diff.1 ((Q _ (S.thd Y)).trans (S.last _ Y))
  refine ⟨U,V,P,S.pos,leading_ne S.diff,S.fst,S.snd,S.thd,?_,fun _ Y=>(B _ Y).1,
    fun _ Y=>(C _ Y).1,fun _ Y=>(B _ Y).2,fun _ Y=>(C _ Y).2⟩
  intro i X T
  exact S.low _ X (((Q _ (S.fst X)).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero h))).dvd_iff.mp T)

theorem Fits.round (H:Fits p k h E L) (S:Branches p h E I J K L W)
    (X:I.Nonempty) (Y:J.Nonempty) (Z:K.Nonempty):
    Rounded p k (Sums.units p h I.card) J.card K.card:=by
  obtain ⟨_,_,P⟩:=H.branch S
  exact P.round X Y Z

theorem Fits.price (H:Fits p k h E L) (S:Branches p h E I J K L W)
    (X:I.Nonempty) (Y:J.Nonempty) (Z:K.Nonempty):
    Radix.cost p k ((I.card-1)/p^h)+Radix.cost p k (J.card-1)+Radix.cost p k (K.card-1)
      <Radix.limit p k:=
  (Radix.compare (card_pos.mpr X)).mp (H.round S X Y Z)

#print axioms Fits.branch
#print axioms Fits.price

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
