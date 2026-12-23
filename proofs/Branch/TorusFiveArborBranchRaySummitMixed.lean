import TorusFiveArborBranchRaySummitLadder
namespace Torus.Pencil.Arbor.Depth.BranchRay.Summit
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


theorem steep (H:Feasible 3 4 12 z) (W:Flow.Budget 3 3 3 4 5 z)
    (T:Tint 3 4 3 z f) (S:Solid 3 3 (f ∘ put i) A) (D:64≤groupSize 3 4 f A):
    ¬Prefix 3 3 4 (child z i):=by
  apply forbid (H.restrict i)
  intro y Y
  have K:=price_step H.lip (agree_digit T A) (i:=i) Y (S _ Y) 3
  have V:=W.three (put_lt i Y)
  rw [full_size S] at K
  norm_num at K V
  omega

theorem basin (H:Feasible 3 4 12 z) (W:Flow.Budget 3 3 3 4 5 z)
    (T:Tint 3 4 4 z g) (i:F):Basin (child z i) (g ∘ put i):=by
  refine ⟨H.restrict _,T.down H.lip _,?_⟩
  intro y Y
  have K:=price_full H.lip (prefix_tint T) Y i 3
  have V:=W.three (put_lt i Y)
  norm_num at K V
  omega

theorem cases (H:Feasible 3 4 12 z) (W:Flow.Budget 3 3 3 4 5 z)
    (T:Tint 3 4 4 z g) (i:F):
    let c:=g ∘ put i
    Peak.Mixed c ∧ Peak.Chart (matrix c 2) ∧ ∀j k u:F,matrix (c ∘ put j) 1 k u≤2:=by
  have K:=basin H W T i
  have M:=mixed K
  exact ⟨M,K.profile M,fun j=>(K.table M j).2.1⟩

theorem full729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put h) A) (o:F):
    ¬Prefix 3 3 4 (child (child (child z i) h) o):=by
  have V:=H.restrict i
  have Q:=T.down H.lip i
  exact steep (V.restrict h) (Flow.level729 H (prefix_tint T) i h)
    (Q.down V.lip h) (fun u U=>S _ (put_lt o U)) (by rw [full_size S];decide)

theorem solo (G:Peak.Solo z f A B i):Shelf (child z i) (sky z i):=by
  apply G.shelf
  intro u S
  exact (cases G.good G.fee G.color 0).1 u fun x X=>S _ (put_lt 0 X)

end Torus.Pencil.Arbor.Depth.BranchRay.Summit
