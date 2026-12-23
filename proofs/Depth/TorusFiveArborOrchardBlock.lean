import TorusFiveArborOrchardBins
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

theorem seal_row (P:PartialPrefix 3 (m+1) d z f A) (Q:PartialPrefix 3 m d (child z i) (f ∘ put i) A)
    (H:Lip 3 z) (X:x<3^m) (C:f (put i x)=A) (Y:y<3^m) (V:f (put i y)=A):
    tint 3 d z (put i y)=tint 3 d z (put i x):=by
  apply z_tint (P _ (put_lt i X) C _ (put_lt i Y) V)
  rw [dy H,pow_succ']
  exact mul_dvd_mul_left _ (Q _ X C _ Y V)

theorem FullSigns.block (G:FullSigns m d (child z i) (f ∘ put i) A)
    (H:Feasible 3 (m+2) n z) (P:PartialPrefix 3 (m+2) d z f A)
    (Q:PartialPrefix 3 (m+1) d (child z i) (f ∘ put i) A):
    PartialPrefix 3 (m+2) (d+1) z f A:=by
  obtain ⟨v,V,W,_⟩:=G 1 one_ne_zero
  have K (x:ℕ) (X:x<3^(m+2)) (C:f x=A):tint 3 d z x=tint 3 d z (put i v):=by
    obtain ⟨l,u,U,rfl⟩:=breakdown X
    by_cases J:l=i
    · subst l;exact seal_row P Q H.lip V W U C
    by_contra D
    let r:=(tint 3 d z (put l u)-tint 3 d z (put i v))/(l-i)
    have R:r≠0:=div_ne_zero (sub_ne_zero.mpr D) (sub_ne_zero.mpr J)
    obtain ⟨y,Y,L,N⟩:=G r R
    have B:=seal_row P Q H.lip V W Y L
    have Z:=bin_cross (l:=l) (C₀:=tint 3 d z (put l u)) (r:=r) P Y L B J
      (div_mul_cancel₀ _ (sub_ne_zero.mpr J)).symm
    have M:0<cross (m+1) d r z i y:=
      lt_of_lt_of_le ((bin_positive U C (rfl:tint 3 d z (put l u)=_)).trans_le Z)
        (single_le_sum (f:=contacts (m+1) d r z i y) (fun _ _=>Nat.zero_le _) (mem_univ l))
    have D₁:=load_any (d:=d) H.free (put_lt i Y) R
    rw [load_step H.lip,pow_succ'] at D₁
    omega
  intro x X C y Y L
  exact equal_tint (P _ X C _ Y L) ((K y Y L).trans (K x X C).symm)

theorem Seven.ready7 (G:Seven z f A i l):
    PartialPrefix 3 3 7 z f A ∧ PartialPrefix 3 2 7 (child z i) (f ∘ put i) A:=by
  obtain ⟨P,Q⟩:=G.six
  by_cases D:Gain 1 7 (child (child z i) l) ((f ∘ put i) ∘ put l) A
  · exact G.advance (by decide:3≤6) (b:=0) rfl P Q D
  have V:=G.active D
  exact ⟨(V.raise G.nine.good.lip).block G.tree.good P Q,
    V.block G.nine.good Q (G.gain (le_refl 6)).share⟩

end Torus.Pencil.Arbor.Depth.Orchard
