import TorusFiveArborSurplusFan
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

def Blocked (F:Finset (Event ι p)):Prop:=
  Set.univ∈F ∨ ∃G⊆F,Stack G ∨ Fan G

theorem all_proper (H:Flow.Listed F) (Q:Set.univ∉F):∀S∈F,Equation S:=by
  intro S I
  exact (H _ I).resolve_left (by rintro rfl;exact Q I)

theorem Blocked.cover (D:Blocked F) (V:∀T∈F,Affine T) (H:Flow.Listed F):Covers F:=by
  rintro ⟨x,X⟩
  have K:Set.univ∉F:=fun I=>X _ I (Set.mem_univ _)
  obtain ⟨G,B,Q⟩:=D.resolve_left K
  have J:∀T∈G,Crosses T:=fun _ I=>crosses (H _ (B I))
  have W:∀T∈G,Equation T:=fun _ I=>all_proper H K _ (B I)
  have L:∃x,Avoids G x:=⟨x,fun _ I=>X _ (B I)⟩
  rcases Q with Z|Z
  · exact Z.covers J W L
  exact Z.covers (fun _ I=>V _ (B I)) J W L

theorem pattern (R:Core G) (V:∀T∈G,Affine T) (H:Flow.Listed G) (L:G.card≤p+1):
    Set.univ∈G ∨ Stack G ∨ Fan G:=by
  by_cases K:Set.univ∈G
  · exact .inl K
  have J:∀T∈G,Crosses T:=fun _ I=>crosses (H _ I)
  have D:=all_proper H K
  have W:G.Nonempty:=by
    by_contra Z
    exact R.cover ⟨0,fun _ I=>False.elim (Z ⟨_,I⟩)⟩
  obtain ⟨S,I⟩:=W
  obtain ⟨v,A⟩:=proper (D _ I)
  have Z:=le_trans (R.distance v ⟨_,mem_filter.mpr ⟨I,A⟩⟩) (card_le_card (filter_subset _ _))
  right
  rcases Z.eq_or_lt with E|E
  · exact .inl (one R E.symm V D)
  exact .inr (two R (by omega) V J D)

def Bounded (F:Finset (Event ι p)):Prop:=
  ∀G⊆F,Core G → G.card≤p+1

theorem obstruction (V:∀T∈F,Affine T) (H:Flow.Listed F) (D:Bounded F):
    (∃x,Avoids F x) ↔ ¬Blocked F:=by
  refine ⟨fun X B=>B.cover V H X,?_⟩
  intro B
  by_contra N
  obtain ⟨G,U,R⟩:=(core_iff V).mp N
  rcases pattern R (fun _ I=>V _ (U I)) (fun _ I=>H _ (U I)) (D _ U R) with K|K
  · exact B (.inl (U K))
  exact B (.inr ⟨G,U,K⟩)

theorem Cheap.bound (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F) (D:Cheap F):
    Bounded F:=by
  obtain ⟨B,_,A,L⟩:=D
  intro G U R
  exact (small P R (lt_of_le_of_lt (sub_count U) L)
    (fun _ T=>V _ (U T)) (fun _ T=>crosses (H _ (U T))) A).2

theorem sharp (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F) (D:Cheap F):
    (∃x,Avoids F x) ↔ ¬Blocked F:=obstruction V H (D.bound P V H)

end Surplus

end Repair

end Torus.Compression
