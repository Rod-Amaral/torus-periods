import TorusFiveArborSurplusSmall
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

noncomputable def exposed (B:Finset (Event ι p)):Finset (Event ι p):=
  B.filter (fun S=>∃v,Private B S v)

omit [Fact p.Prime] in
theorem remaining (F B:Finset (Event ι p)) (L:B⊆F):(F \ (F \ B))=B:=by
  ext i
  simp only [mem_sdiff]
  exact ⟨fun T=>Classical.byContradiction fun N=>T.2 ⟨T.1,N⟩,
    fun T=>⟨L T,fun V=>V.2 T⟩⟩

theorem limit (P:2<p) (R:Core F) (L:(F \ B).card<p)
    (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (D:B⊆F):
    (exposed B).card≤2:=by
  by_contra! K
  obtain ⟨S,T,U,I,J,O,A,M,N⟩:=two_lt_card_iff.mp K
  obtain ⟨I,_,Q⟩:=mem_filter.mp I
  obtain ⟨J,_,W⟩:=mem_filter.mp J
  obtain ⟨O,_,Z⟩:=mem_filter.mp O
  exact three_moves P R L V H Q W Z (mem_inter.mpr ⟨D I,I⟩)
    (mem_inter.mpr ⟨D J,J⟩) (mem_inter.mpr ⟨D O,O⟩) A M N

theorem concurrence (R:Core F) (L:(F \ B).card<p)
    (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (D:B⊆F)
    (I:S∈exposed B) (J:T∈exposed B) (A:S≠T):
    ∃x,x∈S ∧ x∈T ∧ (∀E∈F \ B,x∈E) ∧ Avoids ((B.erase S).erase T) x:=by
  obtain ⟨I,u,Q⟩:=mem_filter.mp I
  obtain ⟨J,v,W⟩:=mem_filter.mp J
  have K:=D I
  have M:=D J
  obtain ⟨Y,C⟩:=tight R L M J W
  obtain ⟨x,X,X₀⟩:=R.witness K
  obtain ⟨s,Z⟩:=H T M v W.1 x
  have X₁:=stays (W.2 _ I A) X s
  have N:Avoids ((B.erase S).erase T) (move x v s):=by
    intro E G
    obtain ⟨U,P⟩:=mem_erase.mp G
    obtain ⟨B₀,B₁⟩:=mem_erase.mp P
    exact still (W.2 _ B₁ U) (X₀ _ (D B₁) B₀) _
  refine ⟨_,X₁,Z,?_,N⟩
  intro E G
  by_contra O
  obtain ⟨G₁,G₂⟩:=mem_sdiff.mp G
  obtain ⟨t,P⟩:=H E G₁ _ (all_changed R L K I Q G) (move x v s)
  have Y₁:move (move x v s) u t∉S:=by
    intro G
    have Q₁:=(V S K).once Q.1 G (t₀:=t) (u₀:=0) (by rwa [zero_move])
    exact O (by rwa [Q₁,zero_move] at P)
  have Y₂:Avoids (F \ touched F v) (move (move x v s) u t):=by
    intro E₀ E₁
    rw [Y,mem_sdiff,mem_insert,mem_sdiff] at E₁
    have F₁:E₀∈B:=Classical.byContradiction fun B₀=>E₁.2 (.inr ⟨E₁.1,B₀⟩)
    by_cases U:E₀=S
    · rwa [U]
    exact still (Q.2 _ F₁ U) (N _
      (mem_erase.mpr ⟨fun E=>E₁.2 (.inl E),mem_erase.mpr ⟨U,F₁⟩⟩)) _
  have B₀:=stays (Q.2 _ J A.symm) Z t
  have U:=collide B₀ P (fun E=>G₂ (E ▸ J)) (mem_filter.mpr ⟨M,W.1⟩)
    (by rw [Y];exact mem_insert_of_mem G) Y₂ V R.cover
  rw [Y,card_insert_of_notMem (show T∉F \ B from fun E=>(mem_sdiff.mp E).2 J)] at U
  omega

end Surplus

end Repair

end Torus.Compression
