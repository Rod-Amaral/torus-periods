import TorusFiveArborTrineNode
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

def Absent (m t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=¬Witness m t D z f A

theorem Absent.down (V:Absent (m+1) (t+1) D z f A) (L:Lip 3 z) (i:F):
    Absent m t D (child z i) (f ∘ put i) A:=by
  rintro ⟨x,X,C,K⟩
  exact V ⟨put i x,put_lt i X,C,(at_child L i).mpr K⟩

theorem Node.repeat_color (S:Node a (t+1) D c (n+1) z f)
    (V:Absent (a+t+3) (t+1) D z f A)
    (P:Present 3 (a+t+3) f A) (i:F):
    ∃l:F,l≠i ∧ Present 3 (a+t+2) (f ∘ put l) A:=by
  by_contra! R
  obtain ⟨x,X,G⟩:=P
  obtain ⟨l,u,U,rfl⟩:=breakdown X
  have K:l=i:=by
    by_contra N
    exact R l N ⟨u,U,G⟩
  subst i
  have M (j:F) (J:j≠l) (y) (Y:y<3^(a+t+2)):f (put j y)≠A:=
    fun L=>R j J ⟨y,Y,L⟩
  have W:=(S.free A).lock S.proof.good S.tint S.depth M
  subst A
  exact V ⟨_,X,rfl,(at_child S.proof.good.lip l).mpr
    (Forced.high (by decide) (S.proof.down l) (S.tint.down S.proof.good.lip l) U (.inl W))⟩

theorem meet (U V:F→Prop) (P:∀i:F,∃l:F,l≠i ∧ U l) (Q:∀i:F,∃l:F,l≠i ∧ V l):
    ∃i:F,U i ∧ V i:=by
  obtain ⟨i,_,I⟩:=P 0
  obtain ⟨j,J,K⟩:=P i
  obtain ⟨l,_,L⟩:=Q 0
  obtain ⟨r,R,M⟩:=Q l
  rcases (show ∀i j l r:F,j≠i → r≠l → i=l ∨ j=l ∨ i=r ∨ j=r by decide) i j l r J R
    with h|h|h|h
  · exact ⟨l,h ▸ I,L⟩
  · exact ⟨l,h ▸ K,L⟩
  · exact ⟨r,h ▸ I,M⟩
  exact ⟨r,h ▸ K,M⟩

theorem Node.agree_absent (S:Node a t D c n z f)
    (U:Absent (a+t+2) t D z f A) (V:Absent (a+t+2) t D z f B)
    (P:Present 3 (a+t+2) f A) (Q:Present 3 (a+t+2) f B):A=B:=by
  induction t generalizing n z f with
  | zero=>
    by_contra N
    obtain ⟨x,X,I⟩:=P
    obtain ⟨y,Y,J⟩:=Q
    exact U ⟨x,X,I,finish_levels (by decide) (S.proof.good.raise_height (Nat.le_succ n)) S.tint X Y
      (fun Z=>N (I.symm.trans (Z.trans J))) (S.free _)⟩
  | succ t ih=>
    have h:=S.proof.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    by_contra N
    have H (i C:F) (K:Solid 3 (a+t+2) (f ∘ put i) C) (A:F)
        (P:Present 3 (a+t+3) f A) (U:Absent (a+t+3) (t+1) D z f A):C=A:=by
      obtain ⟨x,X,I⟩:=P
      by_contra G
      exact U ⟨x,X,I,row_high S.proof S.tint S.depth K X (fun Y=>G (Y.trans I)) (S.free _)⟩
    have W (i:F):Rich (a+t+2) 0 (f ∘ put i):=by
      intro C
      apply card_pos.mpr
      by_contra Z
      have K:Solid 3 (a+t+2) (f ∘ put i) C:=by
        intro x X
        by_contra Y
        exact Z ⟨x,mem_filter.mpr ⟨mem_range.mpr X,Y⟩⟩
      exact N ((H i C K A P U).symm.trans (H i C K B Q V))
    obtain ⟨i,I,J⟩:=meet _ _ (S.repeat_color U P) (S.repeat_color V Q)
    exact N (ih (S.down W i) (U.down S.proof.good.lip i) (V.down S.proof.good.lip i) I J)
end Torus.Pencil.Arbor.Depth.Trine
