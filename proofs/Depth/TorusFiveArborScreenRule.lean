import TorusFiveArborScreenBins
namespace Torus.Pencil.Arbor.Depth.Screen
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

abbrev Eligible (M:F→F→ℕ) (i u:F):Prop:=
  let n:=M i u
  let x:=Matrix.rays M i u 1
  let y:=Matrix.rays M i u 2
  (0<n → x≤27 ∧ y≤27) ∧
  (13≤n → 13≤x → 13≤y →
    3*n≤sumcol M u ∧ Zebra.peak M i 1+Zebra.peak M i 2+5*n≤96) ∧
  (12≤n → 13≤x → 13≤y → 16≤x ∨ 16≤y → 3*n≤sumcol M u) ∧
  (9≤n → 16≤x → 16≤y → 3*n≤sumcol M u)

theorem Panel.rule (G:Panel z g) (i u:F):Eligible (matrix g 3) i u:=
  ⟨fun X=>⟨Matrix.rays_bound G.good G.color X one_ne_zero,
    Matrix.rays_bound G.good G.color X (by decide:(2:F)≠0)⟩,
   fun X Q L=>G.high X Q L,fun X Q L W=>G.middle X Q L W,fun X Q L=>G.both X Q L⟩

abbrev allowed (a b c:ℕ):Prop:=
  (∀i u:F,Eligible (Survey.sample a b c) i u) →
    a=b ∧ a=c ∧ Zebra.top (Zebra.entry a)=12

theorem Panel.read (G:Panel z g)
    (Q:∀a∈Zebra.codes,∀b∈Zebra.codes,∀c∈bucket (target a b),allowed a b c):
    (∀i u:F,matrix g 3 i u=matrix g 3 0 u) ∧ Zebra.top (matrix g 3 0)=12:=by
  let M:=matrix g 3
  have V (v:F):M v 0+M v 1+M v 2=27:=col_sum _ _
  have E:Survey.sample (Zebra.code (M 0)) (Zebra.code (M 1)) (Zebra.code (M 2))=M:=by
    funext i u
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>
      simp [Survey.sample,Zebra.code_entry _ (V _),show (2:F)≠0 by decide,show (2:F)≠1 by decide]
  obtain ⟨Y,U,W⟩:=Q _ (G.marks 0) _ (G.marks 1) _ G.select (by rw [E];exact G.rule)
  have D (i:F):Zebra.entry (Zebra.code (matrix g 3 i))=matrix g 3 i:=funext (Zebra.code_entry _ (V i))
  refine ⟨?_,by rwa [D] at W⟩
  intro i u
  have L:Zebra.code (matrix g 3 0)=Zebra.code (matrix g 3 i):=by
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl
    · rfl
    · exact Y
    exact U
  exact congrFun (by rw [←D i,←L,D]:matrix g 3 i=matrix g 3 0) u

end Torus.Pencil.Arbor.Depth.Screen
