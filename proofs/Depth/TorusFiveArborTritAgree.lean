import TorusFiveArborTritSplit
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

theorem left_over : ∀u v s t:F,u≠v → u≠s → u≠t → v≠s → v≠t → s=t:=by decide

theorem Board.last (h:Board b U f w) (X:x∈rich U w 3) (Y:y∈rich U w 3)
    (xy:x≠y) (zx:z≠x) (zy:z≠y) (A:i∈fibre U w z) (B:j∈fibre U w z)
    (D:¬Solid U f w) (C:c≠0):slope f c i=slope f c j:=by
  obtain ⟨a,R,b,S,H,T⟩:=h.split_of_not X D C
  obtain ⟨l,M,r,N,K,W⟩:=h.split_of_not Y D C
  apply left_over (slope f c a) (slope f c l)
  · exact h.block R S H T (mem_fibre.mp M).1 (by rw [(mem_fibre.mp M).2];exact xy.symm)
  · exact h.block R S H T (mem_fibre.mp A).1 (by rw [(mem_fibre.mp A).2];exact zx)
  · exact h.block R S H T (mem_fibre.mp B).1 (by rw [(mem_fibre.mp B).2];exact zx)
  · exact h.block M N K W (mem_fibre.mp A).1 (by rw [(mem_fibre.mp A).2];exact zy)
  exact h.block M N K W (mem_fibre.mp B).1 (by rw [(mem_fibre.mp B).2];exact zy)

theorem Board.agree (h:Board b U f w) (T:2≤(rich U w 3).card) (R:3≤(rich U w 2).card):
    Solid U f w:=by
  by_contra D
  obtain ⟨x,X,y,Y,xy⟩:=one_lt_card.mp T
  have E:({x,y}:Finset (Fin t)).card<(rich U w 2).card:=by simp [xy];omega
  obtain ⟨z,Z,N⟩:=exists_mem_notMem_of_card_lt_card E
  simp at N
  obtain ⟨i,A,j,B,ij⟩:=two_points Z
  have H:=h.last X Y xy N.1 N.2 A B D (by decide:(1:F)≠0)
  have K:=h.last X Y xy N.1 N.2 A B D (by decide:(2:F)≠0)
  apply ij
  apply h.inj z A B
  unfold slope at H K
  linear_combination 2*H-K
end Torus.Near.Trit
