import TorusFiveArborJettyTables
import TorusFiveArborJettyTerminal
namespace Torus.Pencil.Arbor.Depth.Jetty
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

theorem left_count (f:ℕ→F) (A B i:F) (z:ℕ→ℤ) (d:ℕ):
    groupSize 3 1 (mark d z f A B ∘ put i) 0=frame d z f A i B:=by
  simp only [groupSize,Function.comp_apply,marked,frame,bins]

theorem reduce (H:Lip 3 z) (P:PartialPrefix 3 2 d z f A)
    (Q:Prefix 3 1 d (child z i)) (S:Solid 3 1 (f ∘ put i) A):
    ∃B:F,Solid 3 1 (mark d z f A B ∘ put i) 0:=by
  have K:PartialPrefix 3 1 d (child z i) (f ∘ put i) A:=fun _ X _ _ Y _=>Q _ X _ Y
  have W:0<3^1:=by decide
  refine ⟨tint 3 d z (put i 0),fun x X=>?_⟩
  exact (marked _ _ _ _ _ _).mpr ⟨S _ X,seal_row P K H W (S _ W) X (S _ X)⟩

theorem pass (Y:Verified) (H:Feasible 3 2 n z) (P:PartialPrefix 3 2 d z f A)
    (S:Solid 3 1 (mark d z f A B ∘ put i) 0) (X:x<3^1) (b:ℕ):
    fee f A i+need 2 b (d+1) z (put i x)≤
      fee (mark d z f A B) 0 i+need 2 (b+1) d z (put i x):=by
  have K:frame d z f A i B=3:=(left_count _ _ _ _ _ _).symm.trans (full_size S)
  have V:=(marked _ _ _ _ _ _).mp (S _ X)
  have R (r:F) (L:r≠0):Confluence.peak (frame d z f A) r≤3:=
    (peak_bound H.lip P (put_lt i X) V.1 r).trans
      (ceiling (put_lt i X) (fun _ U=>load_any H.free U L))
  have J:=(Y _ (frame_bound _ _ _ _)).1 i B K (R _ one_ne_zero) (R 2 (by decide))
  rw [fee_eq] at J
  have E:keep (frame d z f A) i B=fee (mark d z f A B) 0 i:=by
    simp only [keep,fee,left_count]
  rw [E] at J
  have :=peak_bound H.lip P (put_lt i X) V.1 1
  have :=peak_bound H.lip P (put_lt i X) V.1 2
  rw [flow_parts]
  norm_num only [Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.Jetty
