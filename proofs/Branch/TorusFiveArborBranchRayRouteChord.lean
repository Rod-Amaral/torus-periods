import TorusFiveArborBranchRayRouteMenu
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


theorem row (H:Feasible 3 1 n z) (T:Tint 3 1 d z f)
    (Q:∀u:F,groupSize 3 1 f u≤2):∃D:Quorum.Poll,Quorum.Model 0 f D:=by
  obtain ⟨u,v,e,L,K⟩:=trio_pair H T
  have P:u≠v:=by
    intro N
    subst v
    have :=Q u
    rw [K] at this
    simp [count] at this
  have B:Binary 1 f u v:=by
    intro x X
    have H:=L (x:F)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using X:x<3)] at H
    rw [H]
    split <;> simp
  exact ⟨_,Quorum.scored P B (by rw [K];simp [count,P.symm]) (by rw [K];simp [count,P])⟩


theorem model (G:Basin z g) (K:∀u:F,Gain 3 4 z g u):
    ∃D:Quorum.Poll,Quorum.Model 2 g D:=by
  have E (i:F):∃D:Quorum.Poll,Quorum.Model 1 (g ∘ put i) D:=by
    have H:=G.good.restrict i
    have T:=G.color.down G.good.lip i
    have L (j:F):∃D:Quorum.Poll,Quorum.Model 0 ((g ∘ put i) ∘ put j) D:=
      row (H.restrict j) (T.down H.lip j) (fun u=>(G.table (mixed G) i).2.1 j u)
    choose L P using L
    exact ⟨_,Quorum.Model.join P (Chord.rules H T
      (fun u=>Chord.lower_gain ((K u).down i) (by decide)) P)⟩
  choose L P using E
  exact ⟨_,Quorum.Model.join P (Chord.rules G.good G.color K P)⟩

theorem rejects (G:Basin z g) (Q:Full (matrix g 2)) (K:∀u:F,Gain 3 4 z g u):False:=by
  obtain ⟨D,P⟩:=model G K
  have T:=P.scale
  have U (u:F):6≤D.win u+D.seen u ∧ D.win u+D.seen u≤12:=by
    rw [←P.count,matrix_sum]
    unfold Full Low High at Q
    rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;> omega
  have S (u:F):D.win u<9:=by
    have :=T.small u;have :=U u;omega
  have J (u v w:F) (X:u≠v) (Y:u≠w) (Z:v≠w):
      0<D.win u → 0<D.win v → False:=by
    intro W V
    obtain ⟨K₁,K₂⟩:=T.few u v w X Y Z W V
    have :=U w
    norm_num at K₂
    omega
  have L:=T.mass
  rw [sum3] at L
  have K₁:=J 0 1 2 (by decide) (by decide) (by decide)
  have K₂:=J 0 2 1 (by decide) (by decide) (by decide)
  have K₃:=J 1 2 0 (by decide) (by decide) (by decide)
  have S₁:=S 0;have S₂:=S 1;have S₃:=S 2
  change D.win 0+D.win 1+D.win 2=9 at L
  by_cases X:0<D.win 0
  · have J₁:=Nat.eq_zero_of_not_pos (K₁ X)
    have J₂:=Nat.eq_zero_of_not_pos (K₂ X)
    omega
  exact K₃ (by omega) (by omega)

end Torus.Pencil.Arbor.Depth.BranchRay.Route
