import TorusFiveArborHalvesMass
namespace Torus.Pencil.Arbor.Depth.Halves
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

theorem match_major (M:Limit k t D z f A) (H:Lip 3 z)
    (P:PartialPrefix 3 (k+t+1) d z f A)
    (Z:PartialPrefix 3 (k+t) D (child z l) (f ∘ put l) A)
    (G:Heavy k t (f ∘ put l) A)
    (Y:y<3^(k+t)) (J:f (put l y)=A) (Q:t<d) (V:d<D)
    (X:x<3^(k+t+1)) (I:f x=A):
    (3:ℤ)^(d+1)∣z (put l y)-z x:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  by_cases L:l=i
  · subst i
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ V.le).trans (Z _ U I _ Y J))
  by_contra C
  obtain ⟨r,R,W⟩:=slope P L U Y I J C
  have K:=mass_cost L U Y J Z V.le W H
  have B:=M _ Q V _ X I r R
  unfold Heavy at G
  have :=Nat.pow_pos (by decide:0<3) (n:=k)
  omega

theorem reunite (M:Limit k t D z f A) (H:Lip 3 z)
    (T:Tint 3 (k+t+1) t z f)
    (G:Balanced k A (t+1) f)
    (Z:∀l:F,PartialPrefix 3 (k+t) D (child z l) (f ∘ put l) A)
    (L:t+1≤D):
    PartialPrefix 3 (k+t+1) D z f A:=by
  obtain ⟨l,V⟩:=G.major
  have pos:0<groupSize 3 (k+t) (f ∘ put l) A:=by
    have :=Nat.pow_pos (by decide:0<3) (n:=k)
    have :=Nat.pow_pos (by decide:0<3) (n:=k+t)
    unfold Heavy at V;omega
  obtain ⟨y,Y⟩:=card_pos.mp pos
  obtain ⟨U,J⟩:=mem_filter.mp Y
  suffices K:∀d:ℕ,t+1≤d→d≤D→PartialPrefix 3 (k+t+1) d z f A from K D L le_rfl
  intro d R
  induction d,R using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d R ih=>
    intro W x X C v Y E
    have F₁ (x:ℕ):=match_major (x:=x) M H (ih (by omega)) (Z l) V (mem_range.mp U) J R W
    have P:=dvd_sub (F₁ _ X C) (F₁ _ Y E)
    rwa [sub_sub_sub_cancel_left] at P
end Torus.Pencil.Arbor.Depth.Halves
