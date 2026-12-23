import TorusFiveArborSurplusTriple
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

theorem small (P:2<p) (R:Core F) (L:(F \ B).card<p)
    (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (D:Free B):
    (F ∩ B).card≤2 ∧ F.card≤p+1:=by
  have K:(F ∩ B).card≤2:=by
    by_contra! G
    obtain ⟨S,T,U,I,J,O,A,M,N⟩:=two_lt_card_iff.mp G
    exact triple P R L V H D I J O A M N
  exact ⟨K,by have :=card_sdiff_add_card_inter F B;omega⟩

def Cheap (F:Finset (Event ι p)):Prop:=∃B⊆F,Free B ∧ (F \ B).card<p

def Local (F:Finset (Event ι p)):Prop:=∀G⊆F,G.card≤p+1 → ∃x,Avoids G x

omit [Fact p.Prime] in
theorem sub_count (U:G⊆F): (G \ B).card≤(F \ B).card:=
  card_le_card fun _ h=>mem_sdiff.mpr ⟨U (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

theorem local_iff (P:2<p) (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (D:Cheap F):
    (∃x,Avoids F x) ↔ Local F:=by
  constructor
  · rintro ⟨x,X⟩ G U _
    exact ⟨x,fun _ M=>X _ (U M)⟩
  intro K
  by_contra N
  obtain ⟨B,_,A,L⟩:=D
  obtain ⟨G,U,R⟩:=(core_iff V).mp N
  have W:=small P R (lt_of_le_of_lt (sub_count U) L)
    (fun _ T=>V _ (U T)) (fun _ T=>H _ (U T)) A
  exact R.cover (K G U W.2)

theorem few (V:∀T∈F,Affine T) (H:∀T∈F,Equation T)
    (D:Free B) (L:(F \ B).card+1<p):∃x,Avoids F x:=by
  by_contra N
  obtain ⟨G,U,R⟩:=(core_iff V).mp N
  have C:=(sub_count (B:=B) U)
  by_cases K:(G ∩ B).Nonempty
  · obtain ⟨S,W⟩:=K
    obtain ⟨I,J⟩:=mem_inter.mp W
    obtain ⟨v,Q⟩:=D _ J
    have :=(tight R (B:=B) (by omega) I J Q).2
    omega
  have Y:G.Nonempty:=by
    by_contra Z
    exact R.cover ⟨0,fun _ W=>False.elim (Z ⟨_,W⟩)⟩
  obtain ⟨S,M⟩:=Y
  obtain ⟨v,A⟩:=proper (H _ (U M))
  have Z:=le_trans (R.distance v ⟨_,mem_filter.mpr ⟨M,A⟩⟩) (card_le_card (filter_subset _ _))
  have I:=card_sdiff_add_card_inter G B
  rw [not_nonempty_iff_eq_empty.mp K,card_empty] at I
  omega

theorem exact_at (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F) (D:Cheap F):
    (∃x,Avoids F x) ↔ Local F:=local_iff P V (fun _ M=>crosses (H _ M)) D

end Surplus

end Repair

end Torus.Compression
