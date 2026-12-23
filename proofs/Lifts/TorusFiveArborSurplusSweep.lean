import TorusFiveArborSurplusPair
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime]
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι}
variable {c:ι→ℕ}  {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Surplus
variable {x y u v w:ι→ZMod p} {t₀ u₀:ZMod p} {S T U E:Event ι p} {F G B C:Finset (Event ι p)}

theorem sweep (L:G.card=p) (H:∀S∈G,Crosses S)
    (A:∀S∈G,Affects S v) (Q:Avoids G x)
    (R:∀S∈G,∀T∈G,S≠T → ∀t,move x v t∈S → move x v t∉T):False:=by
  choose! f W using (fun S M=>H S M _ (A S M) x)
  have Z:0∉G.image f:=by
    intro N
    obtain ⟨S,I,K⟩:=mem_image.mp N
    have B:=W _ I
    rw [K,zero_move] at B
    exact Q _ I B
  have K:(G.image f).card=p:=by
    rw [card_image_of_injOn _ ,L]
    intro S I T J E
    by_contra D
    exact R _ I _ J D _ (W _ I) (by rw [E];exact W _ J)
  have N:G.image f=univ:=eq_of_subset_of_card_le (subset_univ _)
    (by rw [K,card_univ,ZMod.card])
  exact Z (by simp [N])

theorem Stack.covers (L:Stack G) (H:∀S∈G,Crosses S) (D:∀S∈G,Equation S):Covers G:=by
  rintro ⟨x,X⟩
  have B:G.Nonempty:=card_pos.mp (by rw [L.1];exact (prime p).pos)
  obtain ⟨S,I⟩:=B
  obtain ⟨v,A⟩:=proper (D _ I)
  apply sweep (v:=v) L.1 H _ X (fun _ M _ N K _=>L.2 _ M _ N K _)
  intro T J
  by_cases K:T=S
  · rwa [K]
  by_contra N
  obtain ⟨_,z,Z,_⟩:=proper (D _ J)
  obtain ⟨t,W⟩:=H _ I _ A z
  exact L.2 T J S I K _ (stays N Z t) W

theorem Fan.covers (L:Fan G) (V:∀S∈G,Affine S)
    (H:∀S∈G,Crosses S) (D:∀S∈G,Equation S):Covers G:=by
  rintro ⟨x,X⟩
  obtain ⟨y,Y⟩:=L.2.1
  obtain ⟨S,I,T,J,N⟩:=one_lt_card.mp (show 1<G.card by rw [L.1];have:=(prime p).pos;omega)
  obtain ⟨v,A,B⟩:=pair_move (V _ I) (V _ J) (H _ I) (D _ J) N.symm (Y _ J) (Y _ I)
  have C:(G.erase S).card=p:=by rw [card_erase_of_mem I,L.1];omega
  apply sweep (v:=v) C (fun _ M=>H _ (mem_erase.mp M).2) _
    (fun _ M=>X _ (mem_erase.mp M).2)
  · intro U R E Q K t P Z
    exact still B (X _ I) t (L.2.2 _ (mem_erase.mp R).2 _ (mem_erase.mp Q).2 K _ P Z _ I)
  intro U R
  obtain ⟨K,M⟩:=mem_erase.mp R
  by_contra O
  have W:=L.2.2 U M S I K _ (stays O (Y _ M) 1) (stays B (Y _ I) 1) T J
  exact affect (V _ J) (Y _ J) W A

end Surplus

end Repair

end Torus.Compression
