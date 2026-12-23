import TorusFiveArborDuetLow
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem Small.ceiling (G:Binary (a+t+2) f A B) (N:A≠B)
    (E:Barren 3 D t (a+t+1) n z) (T:Tint 3 (a+t+2) t z f)
    (O:OpenLevels 3 (a+t+1) t D z f A) (U:Small (a+t+1) d q z f A) (J:t<d) (W:d<D):
    low (a+t+2) t D z f A≤12*q:=by
  induction t generalizing n d q z f with
  | zero=>
    by_contra! R
    have X:=R.trans_le (low_bound.trans group_le)
    rw [pow_succ' 3 (a+1)] at X
    have small:2*q<3^(a+1):=by omega
    have Y:¬Solid 3 (a+2) f A:=fun H=>U.solid E W (fun j V=>O j (by omega)) H small
    unfold Solid at Y
    push Not at Y
    obtain ⟨y,Y₁,C⟩:=Y
    obtain ⟨x,K⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) R)
    obtain ⟨M,V,L⟩:=mem_filter.mp K
    subst A
    exact L (finish_levels (by decide) (E.good.raise_height (Nat.le_succ n)) T
      (mem_range.mp M) Y₁ C.symm O)
  | succ t ih=>
    by_contra! R
    obtain ⟨i,Y⟩:=low_pick E.good.lip R
    change 4*q<low (a+t+2) t D (child z i) (f ∘ put i) A at Y
    have big:=Y.trans_le low_bound
    have H:=E.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have V:=U.beyond E O J W big
    have O₁:=O.step E.good T V
    have K (s:ℕ):=ih (d:=s) (q:=q/3) (G.down i) (E.down i) (T.down E.good.lip i) O₁
    by_cases M:∃l:F,l≠i ∧ q<groupSize 3 (a+t+2) (f ∘ put l) A
    · obtain ⟨l,L,S⟩:=M
      have :=K d (U.pass E.good.lip L big S) (by omega) W
      omega
    push Not at M
    have :=K (t+1) (reset G N E.good T M) (by omega) (by omega)
    omega

theorem one_column (G:Binary (a+t+3) f A B) (N:A≠B)
    (E:Barren 3 D (t+1) (a+t+2) (n+1) z) (T:Tint 3 (a+t+3) (t+1) z f)
    (O:OpenLevels 3 (a+t+2) (t+1) D z f A) (J:t+1<D)
    (S:∀l:F,l≠i → groupSize 3 (a+t+2) (f ∘ put l) A≤q)
    (small:q<3^(a+t+2)):low (a+t+2) t D (child z i) (f ∘ put i) A≤4*q:=by
  have K:Beyond 3 (a+t+2) f i A:=by
    by_contra R
    unfold Beyond at R
    push Not at R
    have L:i+1≠i:=by simp
    have V:Solid 3 (a+t+2) (f ∘ put (i+1)) A:=R _ L
    have :=S _ L
    rw [solidTotal V] at this
    omega
  have U:=reset G N E.good T S
  have :=Small.ceiling (G.down i) N (E.down i) (T.down E.good.lip i)
    (O.step E.good T K) U (by omega) J
  omega
end Torus.Pencil.Arbor.Depth.Duet
