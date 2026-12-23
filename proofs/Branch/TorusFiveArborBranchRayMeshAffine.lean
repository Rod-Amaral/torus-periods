import TorusFiveArborBranchRayMeshGain
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

variable {v₂:F→ℕ}

theorem count_cell (G:Clan z f A B i l x) (P:∀j:F,num z i j V=n):
    cells z f A i V=3*n:=by
  rw [cells_eq _ G.all,matrix_sum _ 2,sumcol]
  change num z i 0 V+num z i 1 V+num z i 2 V=3*n
  rw [P,P,P];omega

theorem limit_cell (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (P:∀j:F,num z i j V=n) (Y:At (Matrix.next z i) o V y) (R:r≠0):
    load 3 4 r (child z i) y≤n:=by
  have K:=cap G G' N R Y.lt Y.color
  rw [count_cell G P] at K
  have :=short_one G G' N (V+r*(l-i))
  omega

theorem no_affine (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (P:∀j:F,num z i j V=n)
    (W:∀j:F,At (Matrix.next z i) j V (v₂ j)) (R:r≠0)
    (T:∀j:F,tint 3 4 (child z i) (v₂ j)-tint 3 4 (child z i) (v₂ 0)=r*j):False:=by
  have L (j:F):matchAt 3 4 0 r ((v₂ j:ℤ)-v₂ 0)
      (child z i (v₂ j)-child z i (v₂ 0)):=by
    apply trit_match G (W 0) (W j)
    rw [sub_zero,T]
  have K:=twice G (W 0) (W 1) (W 2) (by decide) (by decide) (by decide) (L 1) (L 2)
  rw [P,P] at K
  have H:=limit_cell G G' N P (W 0) R
  have B₁:0<n:=by
    rw [←P 0,num,matrix]
    obtain ⟨j,u,U,Z⟩:=breakdown (W 0).lt
    have I:=(W 0).index
    rw [Z,put_cast] at I
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr U,by
      change Matrix.next z i (put 0 u)=V
      rw [←I,←Z,(W 0).color]⟩⟩
  omega

set_option synthInstance.maxSize 5000
theorem still (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (P:∀j:F,num z i j V=n)
    (W:∀j:F,At (Matrix.next z i) j V (v₂ j)) (R:r≠0)
    (T:short z f A i l (V+r*(l-i))=0):
    ∀j:F,tint 3 4 (child z i) (v₂ j)=tint 3 4 (child z i) (v₂ 0):=by
  let c:F→F:=fun j=>tint 3 4 (child z i) (v₂ j)
  have K (a b:F) (L:a≠b):c a-c b≠r*(a-b):=by
    intro E
    have J:=Tile.weight G (W b) (W a) L (trit_match G (W b) (W a) E)
    have D:=cap G G' N R (W b).lt (W b).color
    rw [P] at J
    rw [T,count_cell G P] at D
    omega
  have L:∀u v r:F,r≠0 → u≠r*(1-0) → v≠r*(2-0) → v-u≠r*(2-1) →
      (u=0 ∧ v=0) ∨ (u= -r*1 ∧ v= -r*2):=by decide
  rcases L (c 1-c 0) (c 2-c 0) r R (K 1 0 (by decide)) (K 2 0 (by decide))
      (by rw [sub_sub_sub_cancel_right];exact K 2 1 (by decide)) with ⟨D,E⟩|⟨D,E⟩
  · intro j
    rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl
    · rfl
    · exact sub_eq_zero.mp D
    exact sub_eq_zero.mp E
  exfalso
  apply no_affine G G' N P W (neg_ne_zero.mpr R)
  intro j
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl
  · rw [mul_zero,sub_self]
  · exact D
  exact E
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
