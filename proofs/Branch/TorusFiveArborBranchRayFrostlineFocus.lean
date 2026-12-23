import TorusFiveArborBranchRayFrostlineStreak
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}

structure Focus (z:ℕ→ℤ) (f:ℕ→F) (i h o A:F):Prop where
  layer:Layer 3 3 6 z f
  mixed:Orchard.Mixed 3 f
  strong:3≤matrix ((f ∘ put i) ∘ put h) 1 o A
  active:busy (matrix (f ∘ put i) 2) h A

theorem Focus.row (G:Focus z f i h o A):Layer 2 4 6 (child z i) (f ∘ put i):=
  G.layer.down G.mixed i

theorem Focus.nine (G:Focus z f i h o A):Orchard.Mixed 2 (f ∘ put i):=
  Landing.per81 G.layer G.mixed i

theorem Focus.solid (G:Focus z f i h o A):
    Solid 3 1 (((f ∘ put i) ∘ put h) ∘ put o) A:=Groups.enough G.strong

theorem Focus.agree (G:Focus z f i h o A):
    PartialPrefix 3 2 3 (child (child z i) h) ((f ∘ put i) ∘ put h) A:=
  (G.row.join_three G.nine G.solid G.active).1

theorem Focus.both (G:Focus z f i h o A) (V:busy (matrix f 3) i A):
    PartialPrefix 3 2 4 (child (child z i) h) ((f ∘ put i) ∘ put h) A:=by
  have P:=(G.row.join_three G.nine G.solid G.active).2
  have U:PartialPrefix 3 1 3 (child (child (child z i) h) o)
      (((f ∘ put i) ∘ put h) ∘ put o) A:=
    fun _ X _ _ Y _=>(pow_dvd_pow _ (by decide:3≤6)).trans (P _ X _ Y)
  apply Peak.gather (Lip.sub G.row.good.lip h) G.agree U (lt_of_lt_of_le (by decide:0<3) G.strong)
  intro r R x X C
  have K:=Peak.limit G.layer.good G.layer.tint (i:=i) (A:=A) R (put_lt h X) C
  have E:=Peak.positive (M:=matrix f 3) (i:=i) (A:=A) V R
  rw [load_step G.row.good.lip] at K
  have L:3≤groupSize 3 1 (((f ∘ put i) ∘ put h) ∘ put o) A:=G.strong
  norm_num only [Nat.reducePow,Nat.reduceAdd] at K ⊢
  omega

theorem Focus.price (G:Focus z f i h o A)
    (Q:PartialPrefix 3 2 4 (child (child z i) h) ((f ∘ put i) ∘ put h) A):
    ∃x<3^2,f (put i (put h x))=A ∧
      9+fuel (matrix ((f ∘ put i) ∘ put h) 1) A o≤need 2 3 4 (child (child z i) h) x:=by
  have P:=(G.row.join_three G.nine G.solid G.active).2
  obtain ⟨x,X,L⟩:=price_all (b:=2) (G.row.down G.nine h).good P G.solid Q rfl
  exact ⟨put o x,put_lt o X,G.solid _ X,L⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
