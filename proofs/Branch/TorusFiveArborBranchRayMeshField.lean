import TorusFiveArborBranchRayTileResult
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

def field (z:ℕ→ℤ) (f:ℕ→F) (A i u:F):Finset ℕ:=
  (range 27).filter fun w=>f (put i w)=A ∧ tint 3 4 z (put i w)=u

def cells (z:ℕ→ℤ) (f:ℕ→F) (A i u:F):ℕ:=(field z f A i u).card

theorem cells_eq (z:ℕ→ℤ) (S:Solid 3 3 (f ∘ put i) A) (u:F):
    cells z f A i u=groupSize 3 3 (Matrix.next z i) u:=by
  unfold cells field groupSize
  congr 1
  apply filter_congr
  intro w W
  exact and_iff_right (S _ (mem_range.mp W))

theorem cells_total (z:ℕ→ℤ) (f:ℕ→F) (A h:F):
    cells z f A h 0+cells z f A h 1+cells z f A h 2=groupSize 3 3 (f ∘ put h) A:=by
  unfold cells field groupSize
  rw [card_filter,card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change _=if f (put h y)=A then (1:ℕ) else 0
  by_cases K:f (put h y)=A
  · rcases Torus.Pencil.Trio.cases3 (tint 3 4 z (put h y)) with J|J|J <;>
      simp only [K,J] <;> decide
  simp [K]

theorem paid (G:Node 3 z f A B) (X:x<3^3) (C:f (put i x)=A) (N:h≠i)
    (Q:U₀-tint 3 4 z (put i x)=r*(h-i)):
    cells z f A h U₀≤mass 3 3 4 z i x r h:=by
  rw [mass,←card_filter]
  apply card_le_card
  intro w W
  obtain ⟨Y,B₁,L⟩:=mem_filter.mp W
  refine mem_filter.mpr ⟨Y,N,?_⟩
  apply tint_match (d:=4) (j:=0) ((G.tint.diff (put_lt i X) (put_lt (a:=3) h (mem_range.mp Y))).mp (C.trans B₁.symm))
    (by rw [pow_zero,one_mul])
  simpa only [zero_add,L,Int.cast_sub,Int.cast_natCast,put_cast] using Q

theorem costs (G:Node 3 z f A B) (X:x<3^3) (C:f (put i x)=A)
    (P:tint 3 4 z (put i x)=V) (N:h≠i) (L:o≠i) (J:h≠o)
    (Q:U₀-V=r*(h-i)) (T:W-V=r*(o-i)):
    cells z f A h U₀+cells z f A o W≤cross 3 4 r z i x:=by
  apply (Nat.add_le_add (paid G X C N (by rw [P];exact Q : U₀-tint 3 4 z (put i x)=r*(h-i)))
    (paid G X C L (by rw [P];exact T : W-tint 3 4 z (put i x)=r*(o-i)))).trans
  rw [←sum_pair J]
  exact sum_le_sum_of_subset (subset_univ _)

theorem one_cost (G:Node 3 z f A B) (X:x<3^3) (C:f (put i x)=A) (N:h≠i)
    (Q:U₀-tint 3 4 z (put i x)=r*(h-i)):
    cells z f A h U₀≤cross 3 4 r z i x:=
  (paid G X C N Q).trans
    (single_le_sum (f:=mass 3 3 4 z i x r) (fun _ _=>Nat.zero_le _) (mem_univ h))
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
