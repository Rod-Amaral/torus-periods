import TorusFiveArborBraidClean
namespace Torus.Pencil.Arbor.Depth.Braid
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem starts (T:Tint 3 a d z f):Prefix 3 a d z:=by
  intro x X y Y
  have K:=Int.modEq_iff_dvd.mp (T _ X _ Y).symm
  exact (dvd_sub_left (dvd_mul_right _ _)).mp
    ((pow_dvd_pow _ (show d≤d+1 by omega)).trans K)

theorem one_more (T:Tint 3 1 0 z f) (C₀:groupSize 3 1 f u=2)
    (X:x<3^1) (A:f x=u):
    Active (root 3 z) ∧ ∃l:F,l≠(x:F) ∧ root 3 z l=root 3 z (x:F):=by
  have L:(x:F).val=x:=by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show x<3 from X)]
  have V:1<groupSize 3 1 f u:=by omega
  obtain ⟨j,J,k,K,O⟩:=one_lt_card.mp V
  obtain ⟨J,M⟩:=mem_filter.mp J
  obtain ⟨K,N⟩:=mem_filter.mp K
  have R:∃y<3^1,y≠x ∧ f y=u:=by
    by_cases D:j=x
    · exact ⟨k,mem_range.mp K,by omega,N⟩
    exact ⟨j,mem_range.mp J,D,M⟩
  obtain ⟨y,Y,U,D⟩:=R
  have E:(y:F).val=y:=by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show y<3 from Y)]
  constructor
  · by_contra P
    have H:groupSize 3 1 f u=3:=by
      unfold groupSize
      rw [filter_eq_self.mpr,card_range,pow_one]
      intro t S
      have W:(t:F).val=t:=by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show t<3 from mem_range.mp S)]
      have Z:root 3 z (t:F)=root 3 z (x:F):=Classical.byContradiction (fun g=>P ⟨_,_,g⟩)
      rw [←root_iff T,W,L] at Z
      exact Z.trans A
    omega
  refine ⟨y,fun H=>U (E.symm.trans ((congrArg ZMod.val H).trans L)),?_⟩
  rw [←root_iff T,E,L,D,A]

theorem lone (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 1 z f)
    (C₀:groupSize 3 1 (f ∘ put i) u=2) (X:x<3^1) (A:f (put i x)=u):
    ¬Quiet 3 2 z ∧ ∃s:F,s≠0 ∧ 3≤gap 2 0 s z (put i x):=by
  have Q:=T.down H.lip i
  obtain ⟨K,l,N,O⟩:=one_more Q C₀ X A
  obtain ⟨s,S⟩:=(H.restrict i).slot K N O
  have R:=S 0 (by decide)
  rw [put_zero,ZMod.val_natCast,Nat.mod_eq_of_lt (show x<3 from X)] at R
  exact ⟨fun P=>(P.sub H.lip i).inactive (Lip.sub H.lip i) K,s,R.1,
    (Nat.mul_le_mul_left 3 R.gap).trans (gap_branch H.lip i 1 0 x s)⟩

end Torus.Pencil.Arbor.Depth.Braid
