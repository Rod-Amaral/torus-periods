import TorusFiveArborPoolMany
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

def Same (p h:ℕ) (S:Finset ι) (L:ι→ℤ):Prop:=
  ∀i∈S,∀j∈S,L i≡L j [ZMOD (p:ℤ)^h]

structure Cell (p k h:ℕ) (L G:ι→ℤ) (E J S:Finset ι):Prop where
  clear:Clear p k L G E
  far:Apart p L J S
  out:J⊆E
  sub:S⊆E
  dense:p^k≤2*J.card
  fst:Same p 1 S L
  col:Same p h S L
  row:Same p h S G

def beyond (p h:ℕ) (S:Finset ι) (L:ι→ℤ) (i:ι):Finset ι:=
  S.filter (fun j=>¬L i≡L j [ZMOD (p:ℤ)^(h+1)])

theorem Cell.outside (H:Cell p k h L G E J S) (B:h≤k) (A:i∈S):
    J.card+(beyond p h S L i).card*p^h≤p^k:=by
  refine many H.clear (H.sub A) ((filter_subset _ _).trans H.sub) H.out
    (fun T=>(mem_filter.mp T).2 (Int.ModEq.refl _)) B ?_ (fun _ T=>H.far _ T i A) ?_
  · intro j T
    obtain ⟨R,V⟩:=mem_filter.mp T
    have X:=Int.modEq_iff_dvd.mp (H.col i A j R)
    exact ⟨X,ratio (h:=h) ⟨X,mt Int.modEq_iff_dvd.mpr V⟩
      (Int.modEq_iff_dvd.mp (H.row i A j R)) _⟩
  exact disjoint_left.mpr fun x U V=>H.far x U x (mem_filter.mp V).1 (by simp)

theorem Cell.mixed (H:Cell p k h L G E J S) (B:h≤k) (N:¬Same p (h+1) S L):
    2≤p^h ∧ 2≤S.card ∧ 2*J.card+S.card*p^h≤2*p^k:=by
  unfold Same at N
  push Not at N
  obtain ⟨i,X,j,Y,D⟩:=N
  have K:0<h:=by
    by_contra! R
    rw [show h=0 by omega] at D
    exact D (H.fst _ X _ Y)
  have V:i≠j:=by rintro rfl;exact D (Int.ModEq.refl _)
  have T:S⊆beyond p h S L i ∪ beyond p h S L j:=by
    intro x Z
    by_cases Q:L i≡L x [ZMOD (p:ℤ)^(h+1)]
    · exact mem_union_right _ (mem_filter.mpr ⟨Z,fun R=>D (Q.trans R.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨Z,Q⟩)
  have F:=Nat.mul_le_mul_right (p^h) ((card_le_card T).trans (card_union_le _ _))
  rw [add_mul] at F
  have:=H.outside B X
  have:=H.outside B Y
  exact ⟨(Fact.out:p.Prime).two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out:p.Prime).pos (show 1≤h from K)),
    one_lt_card.mpr ⟨i,X,j,Y,V⟩,by omega⟩

#print axioms Cell.mixed

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
