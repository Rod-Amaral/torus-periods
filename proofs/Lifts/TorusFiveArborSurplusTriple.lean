import TorusFiveArborSurplusTight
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

theorem twice (P:2<p) (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T)
    (J:T∈F) (K:U∈F) (R:E∈F)
    (Y:Affects T v) (Z:Affects U w) (A:Affects E v) (B:Affects E w)
    (G:¬Affects T w) (D:¬Affects U v) (x:ι→ZMod p):
    ∃s t,move (move x v s) w t∈E ∧ move (move x v s) w t∉T ∧ move (move x v s) w t∉U:=by
  obtain ⟨b,M⟩:=H T J _ Y x
  obtain ⟨c,N⟩:=H U K _ Z x
  obtain ⟨d,I⟩:=H E R _ A (move x w c)
  have L:({b,d}:Finset (ZMod p)).card<(univ:Finset (ZMod p)).card:=by
    rw [card_univ,ZMod.card]
    exact lt_of_le_of_lt (by by_cases Q:b=d <;>simp [Q]) P
  obtain ⟨s,_,S⟩:=exists_mem_notMem_of_card_lt_card L
  simp only [mem_insert,mem_singleton,not_or] at S
  obtain ⟨t,W⟩:=H E R _ B (move x v s)
  refine ⟨s,t,W,still G (fun Q=>S.1 ((V T J).once Y Q M)) _,?_⟩
  rw [exchange] at W ⊢
  apply still D
  intro Q
  have E₀:=(V U K).once Z Q N
  rw [E₀] at W
  exact S.2 ((V E R).once A W I)

theorem three_moves (P:2<p) (R:Core F) (L:(F \ B).card<p)
    (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (Q:Private B S u) (W:Private B T v) (Z:Private B U w)
    (I:S∈F ∩ B) (J:T∈F ∩ B) (K:U∈F ∩ B)
    (A:S≠T) (M:S≠U) (N:T≠U):False:=by
  obtain ⟨I₁,I₂⟩:=mem_inter.mp I
  obtain ⟨J₁,J₂⟩:=mem_inter.mp J
  obtain ⟨K₁,K₂⟩:=mem_inter.mp K
  obtain ⟨Y,C⟩:=tight R L I₁ I₂ Q
  have O:(F \ B).Nonempty:=card_pos.mp (by omega)
  obtain ⟨E,E₀⟩:=O
  obtain ⟨E₁,E₂⟩:=mem_sdiff.mp E₀
  obtain ⟨x,X,X₀⟩:=R.witness I₁
  obtain ⟨s,t,B₀,B₂,B₃⟩:=twice P V H J₁ K₁ E₁ W.1 Z.1
    (all_changed R L J₁ J₂ W E₀) (all_changed R L K₁ K₂ Z E₀) (Z.2 _ J₂ N)
    (W.2 _ K₂ N.symm) x
  have B₄:=stays (Z.2 _ I₂ M) (stays (W.2 _ I₂ A) X s) t
  have G:Avoids (F \ touched F u) (move (move x v s) w t):=by
    intro W₀ F₀
    rw [Y,mem_sdiff,mem_insert,mem_sdiff] at F₀
    have H₀:W₀∈B:=Classical.byContradiction fun E=>F₀.2 (.inr ⟨F₀.1,E⟩)
    by_cases H₁:W₀=T
    · rwa [H₁]
    by_cases H₂:W₀=U
    · rwa [H₂]
    exact still (Z.2 _ H₀ H₂) (still (W.2 _ H₀ H₁)
      (X₀ _ F₀.1 fun E=>F₀.2 (.inl E)) _) _
  have K₀:=collide B₄ B₀ (fun E=>E₂ (E ▸ I₂)) (mem_filter.mpr ⟨I₁,Q.1⟩)
    (by rw [Y];exact mem_insert_of_mem E₀) G V R.cover
  rw [Y,card_insert_of_notMem (show S∉F \ B from fun E=>(mem_sdiff.mp E).2 I₂)] at K₀
  omega

theorem triple (P:2<p) (R:Core F) (L:(F \ B).card<p)
    (V:∀T∈F,Affine T) (H:∀T∈F,Crosses T) (D:Free B)
    (I:S∈F ∩ B) (J:T∈F ∩ B) (K:U∈F ∩ B)
    (A:S≠T) (M:S≠U) (N:T≠U):False:=by
  obtain ⟨u,Q⟩:=D _ (mem_inter.mp I).2
  obtain ⟨v,W⟩:=D _ (mem_inter.mp J).2
  obtain ⟨w,Z⟩:=D _ (mem_inter.mp K).2
  exact three_moves P R L V H Q W Z I J K A M N

end Surplus

end Repair

end Torus.Compression
