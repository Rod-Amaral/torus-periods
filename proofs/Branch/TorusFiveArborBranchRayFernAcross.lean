import TorusFiveArborBranchRayFernEighteen
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix


theorem Rows.sees (G:Rows a z f L) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (U:¬Binary (a+1) (f ∘ put i) A B):0<(L i).seen C:=by
  by_contra! R₁
  apply U
  intro w W
  by_contra U₁
  have D:f (put i w)=C:=by
    rcases (show ∀A B C v:F,A≠B → A≠C → B≠C → v=A ∨ v=B ∨ v=C by decide)
      A B C (f (put i w)) O Y Z with P|P|P
    · exact (U₁ (.inl P)).elim
    · exact (U₁ (.inr P)).elim
    exact P
  have P:0<groupSize 3 (a+1) (f ∘ put i) C:=card_pos.mpr
    ⟨w,mem_filter.mpr ⟨mem_range.mpr W,D⟩⟩
  rw [(G i).model.count] at P
  have :=(G i).model.scale.small C
  omega

structure Apart (a:ℕ) (f:ℕ→F) (i A B:F):Prop where
  diff:A≠B
  full:matrix f (a+1) i A=2*3^a
  third:¬Binary (a+1) (f ∘ put i) A B
  off:∀l:F,i≠l → Binary (a+1) (f ∘ put l) A B
  broad:∀l:F,i≠l → 3^a<matrix f (a+1) l B

theorem Rows.apart (G:Rows a z f L) (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) (a+1) z f)
    (O:A≠B) (Q:(L i).win A=3^a) (V:0<(merge L).win B)
    (U:¬Binary (a+1) (f ∘ put i) A B):Apart a f i A B:=by
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
  have D:=(G.limits H T)
  have S:=G.sees O Y.symm Z.symm U
  have E (l:F) (I:i≠l):0<(L l).win B:=D.neighbor I O Y.symm Z.symm Q (by positivity) V S
  refine ⟨O,G.uniform Q,U,?_,?_⟩
  · intro l I
    by_contra R
    obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
    exact G.closed H T J.symm I K O Y.symm Z.symm Q (E h J.symm) (G.sees O Y.symm Z.symm R)
  intro l I
  rw [matrix,(G l).model.count]
  exact (G l).above B (E l I)

theorem tricolor (O:A≠B) (Y:A≠C) (Z:B≠C) (U:¬Binary m f A B):
    0<groupSize 3 m f C:=by
  by_contra! E
  apply U
  intro w W
  rcases (show ∀A B C v:F,A≠B → A≠C → B≠C → v=A ∨ v=B ∨ v=C by decide)
    A B C (f w) O Y Z with P|P|P
  · exact .inl P
  · exact .inr P
  have K:0<groupSize 3 m f C:=card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_range.mpr W,P⟩⟩
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
