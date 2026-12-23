import TorusFiveArborPoolMeet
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

theorem unique (H:h≤k) {a b:Fin (p^h)}
    (T:X+(p:ℤ)^(k-h)*a.val≡X+(p:ℤ)^(k-h)*b.val [ZMOD (p:ℤ)^k]):a=b:=by
  rw [Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub] at T
  have E:(p:ℤ)^k=(p:ℤ)^(k-h)*(p:ℤ)^h:=by rw [←pow_add,Nat.sub_add_cancel H]
  rw [E,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr
    (Fact.out:p.Prime).ne_zero)),←Int.modEq_iff_dvd,←Int.natCast_pow,
    Int.natCast_modEq_iff] at T
  exact Fin.ext (T.eq_of_lt_of_lt a.isLt b.isLt)

omit [Fact p.Prime] in
theorem Meet.eq (H:Meet p k L G i j X) (T:Meet p k L G i l Y)
    (P:Clear p k L G E) (A:i∈E) (B:j∈E) (C:l∈E)
    (AB:i≠j) (AC:i≠l) (V:(X:ZMod (p^k))=Y):j=l:=by
  rw [ZMod.intCast_eq_intCast_iff,Int.natCast_pow] at V
  exact (H.change V).only P A B C AB AC T

theorem charge (P:Clear p k L G E) (A:i∈E) (B:j∈E) (C:J⊆E)
    (AB:i≠j) (H:Meet p k L G i j X) (D:h≤k) (U:(p:ℤ)^h∣L j-L i)
    (V:∀l∈J,¬(p:ℤ)∣L l-L i) (Z:j∉J):
    J.card+p^h≤p^k:=by
  have F (l:J):∃t,Meet p k L G i l.val t:=unit (V _ l.property) _ _
  choose t R using F
  have W (l:J):i≠l.val:=by
    intro T
    exact V _ l.property (by rw [←T];simp)
  let y (a:Fin (p^h)):=X+(p:ℤ)^(k-h)*a.val
  let f:J⊕Fin (p^h)→ZMod (p^k):=Sum.elim (fun l=>(t l:ZMod (p^k))) (fun a=>(y a:ZMod (p^k)))
  have diff (l:J) (a:Fin (p^h)):f (.inl l)≠f (.inr a):=by
    intro T
    have N:=(R l).eq (H.more D U a.val) P A (C l.property) B (W l) AB T
    exact Z (N ▸ l.property)
  have I:Function.Injective f:=by
    rintro (l|a) (m|b) T
    · exact congrArg Sum.inl (Subtype.ext ((R l).eq (R m) P A (C l.property)
        (C m.property) (W l) (W m) T))
    · exact False.elim (diff l b T)
    · exact False.elim (diff m a T.symm)
    change (y a:ZMod (p^k))=y b at T
    rw [ZMod.intCast_eq_intCast_iff,Int.natCast_pow] at T
    exact congrArg Sum.inr (unique D T)
  simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,ZMod.card] using
    Fintype.card_le_of_injective f I

#print axioms charge

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
