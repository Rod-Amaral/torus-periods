import TorusFiveArborPoolCell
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

theorem Cell.endpoints (H:Cell p k k L G E J S):
    S.card≤1 ∧ Safe p k S L G:=by
  have K:S.card≤1:=by
    apply card_le_one.mpr
    intro i B j C
    by_contra D
    have V:Meet p k L G i j 0:=by
      rw [Meet,zero_mul,Int.modEq_zero_iff_dvd]
      exact Int.modEq_iff_dvd.mp (H.row _ B _ C)
    have R:=charge H.clear (H.sub B) (H.sub C) H.out D V le_rfl
      (Int.modEq_iff_dvd.mp (H.col _ B _ C)) (fun _ T=>H.far _ T i B)
      (fun Z=>H.far j Z j C (by simp))
    have:=H.dense
    have:=pow_pos (Fact.out:p.Prime).pos k
    omega
  exact ⟨K,fun _ X _ Y D=>False.elim (D (card_le_one.mp K _ X _ Y))⟩

theorem Cell.split (H:Cell p k h L G E J S) (B:h<k) (A:Same p (h+1) S L)
    (Q:S.Nonempty):
    ∃f:ι→ZMod p,(∀x,Cell p k (h+1) L G E J (sliceAt S f x)) ∧
      ∀i∈S,∀j∈S,∀t,Meet p k L G i j t → f i=f j:=by
  obtain ⟨l,Z⟩:=Q
  let f:=fun i=>remDigit p h (G i) (G l)
  have V (i:ι) (D:i∈S):G i≡G l+(p:ℤ)^h*(f i).val [ZMOD (p:ℤ)^(h+1)]:=
    Offset.raise (H.row _ D _ Z) (by simp [f])
  refine ⟨f,fun x=>⟨H.clear,fun _ X _ Y=>H.far _ X _ (piece_of Y),H.out,
    piece_of.trans H.sub,H.dense,fun _ X _ Y=>H.fst _ (piece_of X) _ (piece_of Y),
    fun _ X _ Y=>A _ (piece_of X) _ (piece_of Y),?_⟩,?_⟩
  · intro i X j Y
    have K:=V i (piece_of X)
    rw [(mem_filter.mp X).2,←(mem_filter.mp Y).2] at K
    exact K.trans (V _ (piece_of Y)).symm
  intro i X j Y t T
  have R:G i≡G j [ZMOD (p:ℤ)^(h+1)]:=by
    unfold Meet at T
    exact Int.modEq_iff_dvd.mpr ((T.of_dvd (pow_dvd_pow _ B)).dvd_iff.mpr
      (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (A _ X _ Y)) t))
  have D:=(R.sub_right (G l))
  have N:=(leading (Int.modEq_iff_dvd.mp (H.row l Z j Y)) D).2
  simpa only [f,remDigit,sub_zero] using N

#print axioms Cell.split

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
