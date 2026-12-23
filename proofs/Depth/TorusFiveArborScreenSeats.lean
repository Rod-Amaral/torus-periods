import TorusFiveArborScreenClaims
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

theorem in_charge (H:Feasible 3 4 12 z) (U:Finset ℕ) (D:U⊆range (3^3))
    (W:∀y∈U,Exact 3 0 ((y:ℤ)-x)) (q:ℕ) (i:F):
    3*countIn (child z i) x q U≤∑y∈range (3^3),price z (put i x) q (put i y):=by
  let V:=U.filter (fun y=>Meets 3 4 q (child z i) x y 2)
  calc
    _ = ∑_y∈V,3:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
    _ ≤ ∑y∈V,price z (put i x) q (put i y):=by
      apply sum_le_sum
      intro y Y
      obtain ⟨Y,M⟩:=mem_filter.mp Y
      have E:Exact 3 1 ((put i y:ℤ)-put i x):=by
        rw [Exact,dx,pow_succ' _ 1,mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)]
        exact ⟨by rw [pow_one];exact dvd_mul_right _ _,(W _ Y).2⟩
      have F₁:Meets 3 4 q z (put i x) (put i y) 3:=by
        rw [Meets,dx,dy H.lip]
        simpa only [pow_one] using scale_fit (j:=1) M
      exact ticket (by decide:1<2) E F₁
    _ ≤ _:=sum_le_sum_of_subset ((filter_subset _ _).trans D)

theorem out_charge (K:Tight (child z l) (g ∘ put l) B)
    (I:i≠l) (q:ℕ):
    4*countOut z (put i x) q l (g ∘ put l) B≤∑y∈range (3^3),price z (put i x) q (put l y):=by
  rw [countOut,card_filter,mul_sum,Tree.sum_digits 3 2]
  apply sum_le_sum
  intro j _
  split
  next W=>
    let V:=(range (3^2)).filter (fun y=>g (put l (put j y))=B)
    have E:V.card=4:=(K.four j).1
    calc
      _ = ∑_∈V,1:=by simp [E]
      _ ≤ ∑y∈V,price z (put i x) q (put l (put j y)):=by
        apply sum_le_sum
        intro y Y
        have P:put j y∈Zebra.pocket 2 (g ∘ put l) B j:=mem_image.mpr ⟨_,Y,rfl⟩
        have N:Exact 3 0 ((put l (put j y):ℤ)-put i x):=by
          refine ⟨by simp,?_⟩
          rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
            put_cast,put_cast]
          exact I
        exact ticket (by decide:0<2) N (W _ P)
      _ ≤ _:=sum_le_sum_of_subset (filter_subset _ _)
  simp

end Torus.Pencil.Arbor.Depth.Screen
