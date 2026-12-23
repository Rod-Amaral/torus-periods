import TorusFiveArborOrchardFinalTable
namespace Torus.Pencil.Arbor.Depth.Orchard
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
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

theorem Seven.pair (G:Seven z f A i l):
    ∃u:F,2≤bins 1 (f ∘ put i) (tint 3 7 (child z i)) A l u:=by
  let v:=child (child z i) l
  have P:Prefix 3 1 6 v:=fun _ X _ Y=>(G.gain (le_refl 6)).share _ X (G.full _ X) _ Y (G.full _ Y)
  obtain ⟨g,T⟩:=P.tint
  obtain ⟨a,b,e,D,U⟩:=trio_pair (G.nine.good.restrict l) T
  have K:2≤groupSize 3 1 g a:=by rw [U,Pure.count];simp
  obtain ⟨x,X,y,Y,N⟩:=one_lt_card.mp K
  obtain ⟨X,C⟩:=mem_filter.mp X
  obtain ⟨Y,V⟩:=mem_filter.mp Y
  have E:=z_tint (P x (mem_range.mp X) y (mem_range.mp Y))
    ((T.diff (mem_range.mp X) (mem_range.mp Y)).mp (C.trans V.symm))
  refine ⟨tint 3 6 v x,one_lt_card.mpr ⟨x,mem_filter.mpr ⟨X,G.full _ (mem_range.mp X),?_⟩,
    y,mem_filter.mpr ⟨Y,G.full _ (mem_range.mp Y),?_⟩,N⟩⟩
  · exact (Mesh.tint_child (child z i) l 6 x).symm
  exact (Mesh.tint_child (child z i) l 6 y).symm.trans E

theorem unit_pair (X:x<3^1) (Y:y<3^1) (N:x≠y) (P:(3:ℤ)^d∣z y-z x):
    ∃r:F,1≤load 1 d r z x:=by
  have V:(y:F)≠(x:F):=by
    intro K
    have :=congrArg ZMod.val K
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using Y),
      Nat.mod_eq_of_lt (by simpa using X)] at this
    exact N this.symm
  have D:Exact 3 0 ((y:ℤ)-x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using V
  let r:=(tint 3 d z y-tint 3 d z x)/((y:F)-x)
  have L:matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x):=by
    apply tint_match (d:=d) (j:=0) (by rwa [zero_add]) (by rw [pow_zero,one_mul])
    simp [r,div_mul_cancel₀ _ (sub_ne_zero.mpr V)]
  refine ⟨r,?_⟩
  unfold load
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr Y))
  rw [wt_exact _ _ (by decide:0<1) D,ite_eq_left L]
  exact le_rfl

theorem collide (T:Lip 3 z) (P:PartialPrefix 3 2 7 z f A)
    (Q:2≤bins 1 f (tint 3 7 z) A i B):
    ∃x<3^1,f (put i x)=A ∧ tint 3 7 z (put i x)=B ∧
      ∃r:F,1≤load 1 7 r (child z i) x:=by
  obtain ⟨x,X,y,Y,N⟩:=one_lt_card.mp Q
  obtain ⟨X,C,V⟩:=mem_filter.mp X
  obtain ⟨Y,D,W⟩:=mem_filter.mp Y
  have X₁:=mem_range.mp X
  have Y₁:=mem_range.mp Y
  have E:=equal_tint (P _ (put_lt i X₁) C _ (put_lt i Y₁) D) (W.trans V.symm)
  rw [dy T,pow_succ'] at E
  exact ⟨x,X₁,C,V,unit_pair X₁ Y₁ N ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp E)⟩

end Torus.Pencil.Arbor.Depth.Orchard
