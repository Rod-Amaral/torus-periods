import TorusFiveArborCanopyChoose
namespace Torus.Pencil.Arbor.Depth.Canopy
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.PrimeBudget

theorem choose_point (X:x<3^(m+1)) (C:f x=A) (t:ℕ):
    ∃i:F,∃u<3^m,f (put i u)=A ∧
      2*t*groupSize 3 (m+1) f A≤3*(2*t*groupSize 3 m (f ∘ put i) A) ∧
      (2*t*groupSize 3 (m+1) f A=3*(2*t*groupSize 3 m (f ∘ put i) A)→put i u=x):=by
  obtain ⟨l,y,Y,rfl⟩:=breakdown X
  by_cases Z:t=0
  · exact ⟨l,y,Y,C,by simp [Z],fun _=>rfl⟩
  obtain ⟨i,I,M⟩:=choose_branch m f A l
  have P:0<groupSize 3 (m+1) f A:=card_pos.mpr
    ⟨_,mem_filter.mpr ⟨mem_range.mpr X,C⟩⟩
  have K:=Nat.mul_le_mul_left (2*t) I
  rw [mul_left_comm _ 3] at K
  by_cases L:i=l
  · subst i;exact ⟨l,y,Y,C,K,fun _=>rfl⟩
  obtain ⟨u,U⟩:=card_pos.mp (show 0<groupSize 3 m (f ∘ put i) A by omega)
  obtain ⟨U,F₁⟩:=mem_filter.mp U
  refine ⟨i,u,mem_range.mp U,F₁,K,fun E=>False.elim (L (M ?_))⟩
  rw [mul_left_comm 3] at E
  exact Nat.eq_of_mul_eq_mul_left (by omega:0<2*t) E

theorem priority (L:Lip 3 z) (G:Gain (k+t) D z f A) (B₁:Blocks k A t f)
    (X:x<3^(k+t)) (C:f x=A) (b:ℕ):
    ∃y<3^(k+t),f y=A ∧
      (2*t+1)*groupSize 3 (k+t) f A+2*k*3^(k+t)≤3*Duet.late (k+t) b D z y+3^(k+t) ∧
      ((2*t+1)*groupSize 3 (k+t) f A+2*k*3^(k+t)=3*Duet.late (k+t) b D z y+3^(k+t)→y=x):=by
  induction t generalizing x z f with
  | zero=>
    have S:=B₁.solid X C
    refine ⟨x,X,C,?_,fun _=>rfl⟩
    rw [add_zero,full_size S]
    have :=deep_full (m:=k) L G S X b
    omega
  | succ t ih=>
    rw [←add_assoc k t 1] at X G ⊢
    obtain ⟨i,u,U,F₁,R,K⟩:=choose_point X C t
    obtain ⟨v,V,W,M,Z⟩:=ih (L.sub i) (G.down i) (B₁ i) U F₁
    refine ⟨put i v,put_lt i V,W,?_⟩
    have E:=late_charge L G.share (i:=i) V W b
    rw [add_mul _ 1,one_mul] at M Z
    rw [pow_succ' 3 (k+t),mul_left_comm (2*k) 3,
      show 2*(t+1)+1=2*t+3 by omega,add_mul]
    refine ⟨by omega,fun Y=>?_⟩
    have P:=Z (by omega)
    rw [P]
    exact K (by omega)
end Torus.Pencil.Arbor.Depth.Canopy
