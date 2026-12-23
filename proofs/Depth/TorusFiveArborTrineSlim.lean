import TorusFiveArborTrineTally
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

theorem Slim.ceiling (N:B≠A) (R₁:r≠0)
    (E:Barren 3 D t (a+t+1) n z) (T:Tint 3 (a+t+2) t z f)
    (O:OpenLevels 3 (a+t+1) t D z f A) (U:Slim (a+t+1) d q z f A r) (J:t<d) (W:d<D):
    low (a+t+2) t D z f A≤12*q+12*noise (a+t+2) f A B:=by
  induction t generalizing n d q r z f with
  | zero=>
    by_contra! R
    have X:=R.trans_le (low_bound.trans group_le)
    rw [pow_succ' 3 (a+1)] at X
    have small:2*q<3^(a+1):=by omega
    have Y:¬Solid 3 (a+2) f A:=fun H=>U.solid R₁ E W (fun j V=>O j (by omega)) H small
    unfold Solid at Y
    push Not at Y
    obtain ⟨y,Y₁,C⟩:=Y
    obtain ⟨x,K⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) R)
    obtain ⟨M,V,L⟩:=mem_filter.mp K
    subst A
    exact L (finish_levels (by decide) (E.good.raise_height (Nat.le_succ n)) T
      (mem_range.mp M) Y₁ C.symm O)
  | succ t ih=>
    have h:=E.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [show a+(t+1)+2=a+t+2+1 by omega,low_sum E.good.lip,noise_step]
    apply tally (fun j=>groupSize 3 (a+t+2) (f ∘ put j) A) _ _ (fun _=>low_bound)
    · intro i l L Y
      have X:=Y.trans_le low_bound
      have V:=U.beyond R₁ E O J W X
      have O₁:=O.step E.good T V
      obtain ⟨s,S,K⟩:=restart (m:=a+t+1) E.good T L N (noise_away (A:=A) (m:=a+t+2))
      have G:=ih S (E.down i) (T.down E.good.lip i) O₁ K (by omega) (by omega)
      omega
    intro i l L Y Z M
    have X:=Y.trans_le low_bound
    have V:=U.beyond R₁ E O J W X
    have O₁:=O.step E.good T V
    have X₁:3*q<groupSize 3 (a+t+2) (f ∘ put i) A:=
      lt_of_le_of_lt (by omega:3*q≤4*q) X
    have K:=U.pass E.good.lip X₁ L Z M i
    have G:=ih R₁ (E.down i) (T.down E.good.lip i) O₁ K (by omega) W
    omega
end Torus.Pencil.Arbor.Depth.Trine
