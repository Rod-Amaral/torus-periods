import TorusFiveArborBranchRayRouteCrown
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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


theorem Crown.opened (G:Crown z g A) (i u:F):
    table 2 4 z g A i u≠6:=by
  intro L
  have H:=G.basin.good
  have T:=G.basin.color
  have K:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
    intro x X C y Y E
    have D:=mark_prefix T A u _ (put_lt i X)
      (mark_mono (L.trans (G.form.1 i).symm) X C) _ (put_lt i Y)
      (mark_mono (L.trans (G.form.1 i).symm) Y E)
    rw [dy H.lip,pow_succ'] at D
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp D
  have D:groupSize 3 2 (g ∘ put i) A=6:=G.form.1 i
  have P:PartialPrefix 3 3 5 z g A:=by
    apply Peak.gather H.lip (agree_digit T A) K (by omega)
    intro r R x X C
    have B₁:=G.below _ R _ X C
    rw [G.size] at B₁
    norm_num only [Nat.reduceAdd];omega
  obtain ⟨j,J⟩:=G.some
  have W:PartialPrefix 3 2 4 (child z j) (g ∘ put j) A:=by
    intro x X C y Y E
    have D:=P _ (put_lt j X) C _ (put_lt j Y) E
    rw [dy H.lip,pow_succ'] at D
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp D
  obtain ⟨y,Y,C,A₁⟩:=G.basin.power (mixed G.basin) (by rw [G.form.1 j];decide) J W
  have Z:=price_step H.lip (agree_digit T A) (i:=j) Y C 3
  have V:=G.basin.low _ (put_lt j Y)
  have D₁:groupSize 3 2 (g ∘ put j) A=6:=G.form.1 j
  rw [G.form.1 j] at A₁
  rw [G.size,D₁] at Z
  norm_num only [Nat.reduceAdd] at Z;omega

theorem Crown.mass (G:Crown z g A) (i h:F):
    let M:=table 1 3 (child z i) (g ∘ put i) A
    M h 0+M h 1+M h 2=2:=(table_size _ _ _ _ _ _).trans (G.two _ _)

theorem Crown.paired (G:Crown z g A) (i:F):
    ∃h u:F,table 1 3 (child z i) (g ∘ put i) A h u=2:=by
  have V:=G.basin
  obtain ⟨h,J,P⟩:=(V.table (mixed V) i).2.2 A (by rw [G.form.1 i];decide)
  exact ⟨h,mark_pair (V.good.restrict i).lip
    (pair_rise (V.good.restrict i) (V.color.down V.good.lip i) P) J⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Route
