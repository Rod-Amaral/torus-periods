import TorusFiveArborTrinePrice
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

noncomputable def exceptional (m d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  ((range (3^m)).filter fun y=>¬(3:ℤ)^d∣z y-z x).card

theorem representative (T:Tint 3 m t z f) (A:F):
    ∃x<3^m,exceptional m (t+1) z x≤away 3 m f A:=by
  by_cases P:Present 3 m f A
  · obtain ⟨x,X,C⟩:=P
    refine ⟨x,X,card_le_card ?_⟩
    intro y Y
    obtain ⟨K,V⟩:=mem_filter.mp Y
    exact mem_filter.mpr ⟨K,fun E=>V ((T.diff X (mem_range.mp K)).mp (C.trans E.symm))⟩
  refine ⟨0,Nat.pow_pos (by decide),card_le_card ?_⟩
  intro y Y
  obtain ⟨K,_⟩:=mem_filter.mp Y
  exact mem_filter.mpr ⟨K,fun E=>P ⟨y,mem_range.mp K,E⟩⟩

theorem agreement (H:Feasible 3 (t+1+k) (2*(t+1+k)+c) z)
    (J:1≤k) (Q:2*k+c≤heightIndex 3 k) (Y:2*(k+1)+c≤heightIndex 3 (k+1))
    (P:Prefix 3 (t+1+k) t z):
    ∃x<3^(t+1+k),(2*t+5)*exceptional (t+1+k) (t+1) z x≤
      6*(5+2*c)*100^(12*c+26)*3^(t+1+k):=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  rw [show t+1+(a+1)=a+t+2 by omega] at H P ⊢
  obtain ⟨f,T⟩:=P.tint
  obtain ⟨A,M⟩:=concentration H Q Y P T
  obtain ⟨x,X,V⟩:=representative T A
  rw [cost,←pow_mul,show (6*c+13)*2=12*c+26 by omega] at M
  exact ⟨x,X,(Nat.mul_le_mul_left _ V).trans M⟩

theorem ternary_agreement (H:Feasible 3 (t+1+k) (2*(t+1+k)+2) z)
    (J:4≤k) (P:Prefix 3 (t+1+k) t z):
    ∃x<3^(t+1+k),(2*t+5)*exceptional (t+1+k) (t+1) z x≤
      54*10^100*3^(t+1+k):=by
  have U:6*(5+2*2)*100^(12*2+26)=54*10^100:=by norm_num
  rw [←U]
  exact agreement (k:=k) (t:=t) (c:=2) H (by omega) (Torus.Pencil.Fuse.Arbor.ternaryLower J)
    (Torus.Pencil.Fuse.Arbor.ternaryLower (by omega)) P
end Torus.Pencil.Arbor.Depth.Trine
