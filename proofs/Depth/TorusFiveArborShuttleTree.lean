import TorusFiveArborShuttleApply
namespace Torus.Pencil.Arbor.Depth.Shuttle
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

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Pillar
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}

def runs (m:ℕ) (f:ℕ→F) (A:F) (x:ℕ):Prop:=
  ∀k<m,∃y<3^m,f y=A ∧ Exact 3 k ((y:ℤ)-x)

theorem shift_one (E:Exact 3 k ((y:ℤ)-x)) (i:F):
    Exact 3 (k+1) ((put i y:ℤ)-put i x):=by
  unfold Exact
  rw [dx]
  constructor
  · rw [pow_succ'];exact mul_dvd_mul_left _ E.1
  rw [pow_succ' _ (k+1)]
  exact fun W=>E.2 ((mul_dvd_mul_iff_left (by decide:((3:ℕ):ℤ)≠0)).mp W)

theorem reach (V:Binary (m+1) f A B) (Q:¬ConstantClass (m+1) m f)
    (K:3^m<groupSize 3 (m+1) f A):∃x<3^(m+1),f x=A ∧ runs (m+1) f A x:=by
  induction m generalizing f with
  | zero=>
    rw [pow_zero] at K
    obtain ⟨x,X,y,Y,J⟩:=one_lt_card.mp K
    obtain ⟨X,C⟩:=mem_filter.mp X
    obtain ⟨Y,D⟩:=mem_filter.mp Y
    have H:=mem_range.mp X
    have L:=mem_range.mp Y
    refine ⟨x,H,C,fun k U=>⟨y,L,D,?_⟩⟩
    rw [show k=0 by omega]
    have I:(y:F)≠x:=by
      intro W
      have E:=congrArg ZMod.val W
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:y<3),
        Nat.mod_eq_of_lt (by omega:x<3)] at E
      exact J E.symm
    simpa only [put_self] using Chord.exact_edge I (y/3) (x/3)
  | succ m ih=>
    obtain ⟨i,X,_⟩:=Canopy.fullest (m+1) f A
    have E:3^m<groupSize 3 (m+1) (f ∘ put i) A:=by
      rw [pow_succ' _ m] at K
      omega
    obtain ⟨x,Z,C,L⟩:=ih (V.down i) (fun W=>Q (W.up (i:=i))) E
    refine ⟨put i x,put_lt i Z,C,?_⟩
    rintro (_|k) W
    · have R:0<groupSize 3 (m+1) (f ∘ put (i+1)) A:=by
        by_contra! R
        have M:=Scaled.one_color (V.down (i+1)) (Nat.eq_zero_of_le_zero R)
        obtain ⟨w,W,J⟩:=M
        exact Q (ConstantClass.up (i:=i+1) ⟨w,W,fun u U _=>J _ U (by simp)⟩)
      obtain ⟨y,Y⟩:=card_pos.mp R
      obtain ⟨Y,D⟩:=mem_filter.mp Y
      exact ⟨_,put_lt (i+1) (mem_range.mp Y),D,Chord.exact_edge (by simp) y x⟩
    obtain ⟨y,Y,D,U⟩:=L k (by omega)
    exact ⟨_,put_lt i Y,D,shift_one U i⟩

end Torus.Pencil.Arbor.Depth.Shuttle
