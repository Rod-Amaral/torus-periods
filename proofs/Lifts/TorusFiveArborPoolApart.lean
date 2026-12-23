import TorusFiveArborPoolPrice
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

theorem Fits.small (H:Fits p k h E L) (I₁:I⊆E) (J₁:J⊆E)
    (Y:J.Nonempty) (T:Apart p L I J):I.card≤p^k:=by
  obtain ⟨U,V,P,Q⟩:=H
  have B:Apart p U I J:=by
    intro i X j Z K
    have N:=(Q _ (I₁ X)).sub (Q _ (J₁ Z))
    exact T i X j Z ((N.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero h))).dvd_iff.mp K)
  exact reserve (Nat.zero_add k).symm P I₁ J₁ Y B (origin _ _ _ 0 0) (origin _ _ _ 0 0)

theorem Fits.first (H:Fits p k h E L) (I₁:I⊆E) (J₁:J⊆E) (K₁:K⊆E)
    (X:I.Nonempty) (Y:J.Nonempty) (Z:K.Nonempty)
    (A:Fixed L I α) (B:Fixed L J β) (C:Fixed L K γ)
    (AB:α≠β) (BC:β≠γ) (CA:γ≠α):
    Rounded p k I.card J.card K.card:=by
  obtain ⟨U,V,P,Q⟩:=H
  have F {T:Finset ι} {μ:ZMod p} (D:T⊆E) (Y:Fixed L T μ):Fixed U T μ:=by
    intro i R
    rw [←Y i R,ZMod.intCast_eq_intCast_iff]
    exact (Q _ (D R)).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero h))
  exact (fit_iff (card_pos.mpr X) (card_pos.mpr Y) (card_pos.mpr Z)).mp
    (fit ι k P (F I₁ A) (F J₁ B) (F K₁ C) I₁ J₁ K₁ X Y Z AB BC CA)

theorem Fits.both (H:Fits p k h E L) (S:Branches p h E I J K L W)
    (X:I.Nonempty) (Y:J.Nonempty) (_Z:K.Nonempty):
    I.card≤p^k ∧ J.card+K.card≤p^k:=by
  obtain ⟨U,V,P⟩:=H.branch S
  have M:High p h U (J∪K):=by
    intro j R
    exact (mem_union.mp R).elim (P.mid j) (P.top j)
  have D:Disjoint J K:=by
    rw [disjoint_left]
    exact fun _ R T=>P.diff ((P.last _ T).symm.trans (P.zero _ R))
  rw [←card_union_of_disjoint D]
  have T:=P.low.apart M P.pos
  exact ⟨reserve (Nat.zero_add k).symm P.clear P.fst (union_subset P.snd P.thd)
    (Y.mono subset_union_left) T (origin _ _ _ 0 0) (origin _ _ _ 0 0),
    reserve (Nat.zero_add k).symm P.clear (union_subset P.snd P.thd) P.fst X T.flip
      (origin _ _ _ 0 0) (origin _ _ _ 0 0)⟩

#print axioms Fits.first
#print axioms Fits.both

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
