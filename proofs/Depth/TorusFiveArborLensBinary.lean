import TorusFiveArborLensGain
namespace Torus.Pencil.Arbor.Depth.Lens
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

theorem different3 (i j l A B C:F) (I:j≠i) (K:l≠i) (J:j≠l) (N:A≠B)
    (U:C≠A) (V:C≠B):
    ∃r:F,r≠0 ∧ B-A=r*(j-i) ∧ C-A=r*(l-i):=by
  revert i j l A B C
  decide +kernel

theorem Woven.binary (S:Woven k A B t f) (N:A≠B)
    (H:Feasible 3 (k+t+1) n z) (T:Tint 3 (k+t+1) t z f):
    Binary (k+t+1) f A B:=by
  induction t generalizing n z f with
  | zero=>
    intro w W
    by_contra! R
    obtain ⟨x,X,C⟩:=S.find
    obtain ⟨y,Y,E⟩:=S.flip.find
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    obtain ⟨j,v,V,rfl⟩:=breakdown Y
    obtain ⟨l,h,Q,rfl⟩:=breakdown W
    have same {i l:F} {u h:ℕ} (X:u<3^k) (Y:h<3^k) (L:l=i):f (put l h)=f (put i u):=by
      subst l
      apply (T.diff (put_lt i Y) (put_lt i X)).mpr
      rw [dy H.lip,pow_one];exact dvd_mul_right _ _
    have I:j≠i:=fun B₁=>N (C.symm.trans ((same U V B₁).symm.trans E))
    have L:l≠i:=fun B₁=>R.1 ((same U Q B₁).trans C)
    have J:j≠l:=fun B₁=>R.2 ((same V Q B₁.symm).trans E)
    obtain ⟨r,R₁,A₁,A₂⟩:=different3 _ _ _ _ _ _ I L J N R.1 R.2
    have K:=Nat.pow_pos (by decide:0<3) (n:=k)
    apply T.no_double H (i:=i) (j:=j) (l:=l) ⟨u,U,C⟩ _ _ I L J R₁ A₁ A₂
    · unfold Majority
      rw [Sector.solid T H.lip V E]
      omega
    unfold Majority
    rw [Sector.solid T H.lip Q rfl]
    omega
  | succ t ih=>
    have h:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    intro x X
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    exact ih (S.down i) (H.restrict i) (T.down H.lip i) _ U
end Torus.Pencil.Arbor.Depth.Lens
