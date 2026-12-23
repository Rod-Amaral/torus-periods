import TorusFiveArborScreenSame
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

noncomputable def countIn (z:ℕ→ℤ) (x q:ℕ) (U:Finset ℕ):ℕ:=
   (U.filter (fun y=>Meets 3 4 q z x y 2)).card

noncomputable def countOut (z:ℕ→ℤ) (x q:ℕ) (l:F) (g:ℕ→F) (A:F):ℕ:=
   (univ.filter (fun j:F=>∀y∈Zebra.pocket 2 g A j,Meets 3 4 q z x (put l y) 2)).card

theorem in_total (U:Finset ℕ) (W:∀y∈U,
    Exact 3 0 ((y:ℤ)-x) ∧ matchAt 3 4 0 r ((y:ℤ)-x) (z y-z x)):
    U.card≤∑q∈Sheaf.rays 2 r,countIn z x q U:=by
  simp only [countIn,card_filter]
  rw [sum_comm]
  apply le_trans (b:=∑_∈U,1)
  · simp
  apply sum_le_sum
  intro y Y
  obtain ⟨q,Q,C,M⟩:=Sector.extend (W _ Y).1 (W _ Y).2 (by decide:0<2)
  rw [←card_filter]
  exact card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr Q,C⟩,M⟩⟩

theorem out_total (H:Feasible 3 4 12 z) (T:Tint 3 4 4 z g)
    (K:Tight (child z l) (g ∘ put l) B) (X:x<3^3)
    (I:i≠l) (D:B-g (put i x)=r*(l-i)):
    3≤∑q∈Sheaf.rays 2 r,countOut z (put i x) q l (g ∘ put l) B:=by
  simp only [countOut,card_filter]
  rw [sum_comm]
  apply le_trans (b:=∑_j:F,1)
  · simp
  apply sum_le_sum
  intro j _
  obtain ⟨y,Y⟩:=card_pos.mp (by rw [K.pocket_count];decide:0<(Zebra.pocket 2 (g ∘ put l) B j).card)
  obtain ⟨Y₁,C,_⟩:=Zebra.pocket_info Y
  obtain ⟨Z,M⟩:=Sector.aim T (I:=l) (L:=i) Y₁ X C rfl D I
  obtain ⟨q,Q,R,E⟩:=Sector.extend Z M (by decide:0<2)
  rw [←card_filter]
  refine card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr Q,R⟩,?_⟩⟩
  intro w W
  have K₁:(↑(3:ℕ):ℤ)^1∣(w:ℤ)-y:=by
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    exact (Zebra.pocket_info Y).2.2.trans (Zebra.pocket_info W).2.2.symm
  have P₁:Meets 3 4 q z (put i x) (put l y) 2:=E
  apply P₁.trans
  rw [Meets,fits,Int.modEq_iff_dvd,dx,dy H.lip]
  apply dvd_sub
  · obtain ⟨a,F₁⟩:=K₁
    rw [F₁]
    exact ⟨q*a,by norm_num;ring⟩
  exact dvd_mul_of_dvd_right (K.common Y W) _

end Torus.Pencil.Arbor.Depth.Screen
