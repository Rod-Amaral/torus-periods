import TorusFiveArborTrineShadow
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

theorem Node.force_present (S:Node a t D c n z f)
    (R:Rich (a+t+2) (high (a+t+2) t D z) f)
    (U:Absent (a+t+2) t D z f A) (P:Present 3 (a+t+2) f A)
    (N:B≠A):Present 3 (a+t+2) f B:=by
  by_contra G
  obtain ⟨C,V,_,Y⟩:=third N
  have K:Binary (a+t+2) f C A:=by
    intro x X
    by_cases M:f x=A
    · exact .inr M
    exact .inl (Y _ M (fun Z=>G ⟨x,X,Z⟩))
  have J:Scene a t D n z f C A:=⟨S.proof,S.tint,S.depth,K,V,S.free⟩
  apply (R A).not_ge
  have :=K.total V
  have :=J.few P U
  have :=away_sum 3 (a+t+2) f A
  omega

theorem Node.unique (S:Node a t D c n z f)
    (R:Rich (a+t+2) (high (a+t+2) t D z) f)
    (U:Absent (a+t+2) t D z f A) (V:Absent (a+t+2) t D z f B):A=B:=by
  by_contra N
  have L:¬Present 3 (a+t+2) f A:=fun P=>N (S.agree_absent U V P (S.force_present R U P (Ne.symm N)))
  have W:¬Present 3 (a+t+2) f B:=fun P=>N (S.agree_absent U V (S.force_present R V P N) P)
  obtain ⟨C,_,_,Y⟩:=third (Ne.symm N)
  obtain ⟨x,X⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (R C))
  obtain ⟨K,G⟩:=mem_filter.mp X
  have X₁:=mem_range.mp K
  exact G (Y _ (fun Z=>L ⟨x,X₁,Z⟩) (fun Z=>W ⟨x,X₁,Z⟩))

theorem Node.start (S:Node a t D c n z f)
    (R:Rich (a+t+2) (high (a+t+2) t D z) f):0<t:=by
  by_contra! L
  have T:t=0:=by omega
  subst t
  apply (R 0).not_ge
  apply card_le_card
  intro x X
  obtain ⟨V,_⟩:=mem_filter.mp X
  obtain ⟨y,Y⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (R (f x)))
  obtain ⟨K,C⟩:=mem_filter.mp Y
  exact mem_filter.mpr ⟨V,finish_levels (by decide)
    (S.proof.good.raise_height (Nat.le_succ n)) S.tint (mem_range.mp V)
    (mem_range.mp K) C.symm (S.free _)⟩
end Torus.Pencil.Arbor.Depth.Trine
