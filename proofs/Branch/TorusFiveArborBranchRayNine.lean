import TorusFiveArborBranchRayPair
namespace Torus.Pencil.Arbor.Depth.BranchRay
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
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}

theorem match_major (M:Rich (k+2) 1 D z f A) (H:Lip 3 z)
    (T:Tint 3 (k+2) 1 z f)
    (P:PartialPrefix 3 (k+2) d z f A)
    (Z:∀l:F,PartialPrefix 3 (k+1) D (child z l) (f ∘ put l) A)
    (G:3^k<groupSize 3 (k+1) (f ∘ put l) A)
    (Y:y<3^(k+1)) (J:f (put l y)=A) (Q:1<d) (V:d<D)
    (X:x<3^(k+2)) (I:f x=A):
    (3:ℤ)^(d+1)∣z (put l y)-z x:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  by_cases L:l=i
  · subst i
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ V.le).trans (Z l _ U I _ Y J))
  by_contra C
  obtain ⟨r,R,W⟩:=slope P L U Y I J C
  obtain ⟨v,E,A₁,K⟩:=extra G y
  have B₁:=complete H T (Z i) V U I
  apply avoid_pair M Q V X I (put_lt l Y) (put_lt l E) R _ _ _ _ B₁ W
  · change ¬(↑(3:ℕ):ℤ)∣(put l y:ℤ)-put i u
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast]
    exact Ne.symm L
  · rw [dx];exact dvd_mul_right _ _
  · rw [dx,pow_two,Nat.cast_ofNat,Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)]
    exact K
  rw [dy H,pow_succ']
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ V).trans (Z l _ Y J _ E A₁))

theorem lift_nine (M:Rich (k+2) 1 D z f A) (H:Lip 3 z)
    (T:Tint 3 (k+2) 1 z f)
    (Z:∀l:F,PartialPrefix 3 (k+1) D (child z l) (f ∘ put l) A)
    (G:3^(k+1)<groupSize 3 (k+2) f A) (L:1<D):
    PartialPrefix 3 (k+2) D z f A:=by
  have big:∃l:F,3^k<groupSize 3 (k+1) (f ∘ put l) A:=by
    by_contra! R
    have V:=sum_le_sum (s:=univ) (f:=fun i:F=>groupSize 3 (k+1) (f ∘ put i) A)
      (g:=fun _:F=>3^k) (fun i _=>R i)
    rw [←sizes,sum_const,card_univ,ZMod.card,smul_eq_mul,←pow_succ'] at V
    exact G.not_ge V
  obtain ⟨l,V⟩:=big
  obtain ⟨y,Y⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) V)
  obtain ⟨U,J⟩:=mem_filter.mp Y
  suffices K:∀d:ℕ,1<d→d≤D→PartialPrefix 3 (k+2) d z f A from K D L le_rfl
  intro d R
  induction d,R using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d R ih=>
    intro W x X C v Y E
    have F₁ (x:ℕ):=match_major (x:=x) M H T (ih (by omega)) Z V (mem_range.mp U) J R W
    have P:=dvd_sub (F₁ _ X C) (F₁ _ Y E)
    rwa [sub_sub_sub_cancel_left] at P
end Torus.Pencil.Arbor.Depth.BranchRay
