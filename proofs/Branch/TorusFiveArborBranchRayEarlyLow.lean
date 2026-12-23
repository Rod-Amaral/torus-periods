import TorusFiveArborBranchRayEarlyExit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Early
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
variable {P:Policy p} {V:ℕ→ℤ} {C:Policy 3}
open Torus.Pencil.Arbor.Depth.Tip

theorem low (H:Feasible 3 3 (b+4) V) (E:Account 3 3 b 2 V C)
    (Q:¬Quiet 3 3 V) (_B:3≤b):
    Prefix 3 3 1 V ∧ C 0 0 1=9 ∧ C 0 0 2=9:=by
  have K:Feasible 3 (1+2) (1+2+(b+1)) V:=by rwa [show 1+2+(b+1)=b+4 by omega]
  have F₁ (r:F) (R:r≠0):C 0 0 r=9:=by
    obtain ⟨y,Y,U⟩:=Tip.full_sign H Q R
    have W:=(E.valid Y (allowed_iff.mpr (show 0<b+1 ∧ (r≠0 ∨ 0+1=b+1)
      from ⟨by omega,.inl R⟩)))
    rw [E.local_eq (by simp:(3:ℤ)^0∣V y-V 0)]
    exact le_antisymm W.2 (U.ge.trans W.1)
  exact ⟨initial_prefix (by decide) K E,F₁ 1 one_ne_zero,F₁ 2 (by decide)⟩

theorem live (H:Feasible 3 3 (b+4) V) (E:Account 3 3 b 2 V C)
    (Q:¬Quiet 3 3 V) (_B:3≤b) (P₁:Prefix 3 3 2 V) (i j:F):
    Active (root 3 (child (child V i) j)):=by
  have K:Feasible 3 (1+2) (1+2+(b+1)) V:=by rwa [show 1+2+(b+1)=b+4 by omega]
  have L:=row_live (by decide) K E (by decide) Q P₁.flat i
  have W:Prefix 3 2 1 (child V i):=by
    intro x X y Y
    have D:=P₁ _ (put_lt i X) _ (put_lt i Y)
    rw [dy H.lip,Nat.cast_ofNat,show (3:ℤ)^2=3*3^1 by decide,
      Int.mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)] at D
    exact D
  have U:Feasible 3 (0+2) (0+2+(b+1)) (child V i):=by
    rw [show 0+2+(b+1)=b+3 by omega];exact H.restrict i
  have X₁:=row_live (by decide) U (E.descend H.lip (by decide) i)
    (by decide) L W.flat j
  by_contra Z
  exact X₁ (all_quiet (Lip.sub U.lip j) Z (fun _=>zero_quiet 3 _))
end Torus.Pencil.Arbor.Depth.BranchRay.Early
