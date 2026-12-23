import TorusFiveArborOrchardSix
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

def bins (m:ℕ) (f g:ℕ→F) (A i u:F):ℕ:=
  #((range (3^m)).filter fun y=>f (put i y)=A ∧ g (put i y)=u)

theorem bin_positive (X:x<3^m) (C:f (put i x)=A) (D:g (put i x)=B):
    0<bins m f g A i B:=card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr X,C,D⟩⟩

theorem bin_total (m:ℕ) (f g:ℕ→F) (A i:F):
    ∑u:F,bins m f g A i u=groupSize 3 m (f ∘ put i) A:=by
  let U:=(range (3^m)).filter fun y=>f (put i y)=A
  have E:=card_eq_sum_card_fiberwise (s:=U) (t:=(univ:Finset F)) (f:=fun y=>g (put i y))
    (fun _ _=>mem_univ _)
  simpa only [bins,U,filter_filter,groupSize,Function.comp_apply] using E.symm

def contacts (m d:ℕ) (r:F) (z:ℕ→ℤ) (i:F) (x:ℕ) (l:F):ℕ:=∑y∈range (3^m),if l≠i ∧
        matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) then 1 else 0

theorem bin_cross (P:PartialPrefix 3 (m+1) d z f A) (X:x<3^m) (C:f (put i x)=A)
    (D:tint 3 d z (put i x)=B) (J:l≠i)
    (L:C₀-B=r*(l-i)):
    bins m f (tint 3 d z) A l C₀≤contacts m d r z i x l:=by
  unfold contacts bins
  rw [←Nat.cast_id (Finset.card _),←sum_boole]
  apply sum_le_sum
  intro y Y
  split
  next W=>
    have H:matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
      apply tint_match (d:=d) (j:=0)
        (by rw [zero_add];exact P _ (put_lt i X) C _ (put_lt l (mem_range.mp Y)) W.1)
        (by rw [pow_zero,one_mul])
      have cast (e:F) (a:ℕ):(put e a:F)=e:=by simp [put,show (3:F)=0 by decide]
      simpa [D,W.2,cast] using L
    rw [ite_eq_left ⟨J,H⟩]
  omega

theorem cross_bins (P:PartialPrefix 3 (m+1) d z f A) (X:x<3^m) (C:f (put i x)=A)
    (D:tint 3 d z (put i x)=B) (r:F):
    Matrix.rays (bins m f (tint 3 d z) A) i B r≤cross m d r z i x:=by
  have K:=bin_cross (l:=i+1) (C₀:=B+r) P X C D (by simp) (r:=r) (by ring)
  have L:=bin_cross (l:=i-1) (C₀:=B-r) P X C D (by simp) (r:=r) (by ring)
  apply (Nat.add_le_add K L).trans
  have N:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) i
  rw [←sum_pair N]
  exact sum_le_sum_of_subset (subset_univ _)

end Torus.Pencil.Arbor.Depth.Orchard
