import TorusFiveArborTrineNeighbor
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

theorem adjacent (E:Barren 3 D (t+1) (a+t+2) (n+1) z) (T:Tint 3 (a+t+3) (t+1) z f)
    (O:OpenLevels 3 (a+t+2) (t+1) D z f A) (J:t+1<D)
    (V:away 3 (a+t+2) (f ∘ put l) B≤q) (N:B≠A) (i:F):
    low (a+t+2) t D (child z i) (f ∘ put i) A≤16*q:=by
  by_cases L:l=i
  · subst l;exact low_bound.trans ((minority_size N).trans (V.trans (by omega)))
  by_cases S:q<3^(a+t+2)
  · by_cases W:∃j:F,j≠i ∧ j≠l ∧ Present 3 (a+t+2) (f ∘ put j) A
    · obtain ⟨j,K,Y,H⟩:=W
      have P:=noise_bound T E.good (Ne.symm Y) (Ne.symm K) (Ne.symm L) V H N
      change noise (a+t+2) (f ∘ put i) A B≤q at P
      have G:=away_sum 3 (a+t+2) (f ∘ put l) B
      obtain ⟨u,U⟩:=card_pos.mp (show 0<groupSize 3 (a+t+2) (f ∘ put l) B by omega)
      obtain ⟨X,Z⟩:=mem_filter.mp U
      have R:Beyond 3 (a+t+2) f i A:=⟨l,L,u,mem_range.mp X,fun C=>N (Z.symm.trans C)⟩
      obtain ⟨r,R₁,Y₁⟩:=restart E.good T L N V
      have :=Slim.ceiling N R₁ (E.down i) (T.down E.good.lip i) (O.step E.good T R) Y₁ (by omega) J
      omega
    have H (j:F) (K:j≠i):groupSize 3 (a+t+2) (f ∘ put j) A≤q:=by
      by_cases Y:j=l
      · subst j;exact (minority_size N).trans V
      by_contra! R
      obtain ⟨x,X⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) R)
      obtain ⟨P,C⟩:=mem_filter.mp X
      exact W ⟨j,K,Y,x,mem_range.mp P,C⟩
    exact (single_row E T O J H S).trans (by omega)
  exact (low_bound.trans group_le).trans (by omega)

theorem spread (E:Barren 3 D (t+1) (a+t+2) (n+1) z) (T:Tint 3 (a+t+3) (t+1) z f)
    (O:OpenLevels 3 (a+t+2) (t+1) D z f A) (J:t+1<D)
    (V:away 3 (a+t+2) (f ∘ put l) B≤q) (N:B≠A):
    groupSize 3 (a+t+3) f A≤48*q+high (a+t+3) (t+1) D z:=by
  apply low_plus.trans
  apply Nat.add_le_add_right
  rw [low_sum E.good.lip]
  have K:=sum_le_sum (s:=univ) (fun i _=>adjacent E T O J V N i)
  rwa [sum_const,card_univ,ZMod.card,smul_eq_mul,←mul_assoc] at K
end Torus.Pencil.Arbor.Depth.Trine
