import TorusFiveArborBranchRayZebraHeavy
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route


theorem warm (G:Basin z g) (D:4≤matrix g 2 i A)
    (Q:Hot (matrix g 2) i A):PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  obtain ⟨r,R,K|K⟩:=Q
  · exact G.tone (mixed G) D R K
  exact G.gate_tone (mixed G) R K

theorem push (G:Basin z g) (Q:Ordinary (matrix g 2))
    (W:sumcol (matrix g 2) A=12 → PartialPrefix 3 3 5 z g A):
    Gain 3 4 z g A:=by
  refine ⟨agree_digit G.color A,fun i=>?_⟩
  have K:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
    by_cases D:matrix g 2 i A≤1
    · exact Route.unique D _ _
    obtain ⟨V,_,_,U|U⟩:=Q i A (by omega)
    · exact warm G V U
    intro x X C y Y E
    have B₁:=W U _ (put_lt i X) C _ (put_lt i Y) E
    rw [dy G.good.lip,pow_succ'] at B₁
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp B₁
  refine ⟨K,fun j=>⟨?_,fun _=>trivial⟩⟩
  by_cases L:matrix g 2 i A≤1
  · have V:groupSize 3 2 (g ∘ put i) A≤1:=L
    rw [row_sum (i:=j) 1 _ _ zero_ne_one] at V
    apply Route.unique
    norm_num only [Nat.reduceAdd]
    omega
  have P:Peak.Both (matrix g 2) i A:=⟨(Q i A (by omega)).2.1,(Q i A (by omega)).2.2.1⟩
  apply trio_push (G.good.restrict i).lip K _ j
  intro r R x X C
  have Z:=Peak.blocked G.good G.color P R X C
  norm_num at Z;omega

theorem rejects (G:Basin z g) (Q:4≤Low (matrix g 2)) (L:High (matrix g 2)≤12) (K:∀u:F,Gain 3 4 z g u):False:=by
  obtain ⟨D,P⟩:=model G K
  have T:=P.scale
  have U (u:F):4≤D.win u+D.seen u ∧ D.win u+D.seen u≤12:=by
    rw [←P.count,matrix_sum]
    unfold Low at Q
    unfold High at L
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


theorem change (G:Basin z g) (Q:4≤Low (matrix g 2)) (L:High (matrix g 2)≤12):
    ∃A:F,sumcol (matrix g 2) A=12 ∧ ¬PartialPrefix 3 3 5 z g A:=by
  by_contra! K
  exact rejects G Q L fun _=>push G ((selection G).2 Q L).1 (K _)

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
