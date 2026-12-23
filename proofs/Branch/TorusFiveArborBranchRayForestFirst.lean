import TorusFiveArborBranchRayForestLower
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forest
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
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry

theorem first27 (G:Ferry.Stage z f) (W:Orchard.Mixed 3 f) (P:Pattern f i A B C)
    (U:Roomy 3 3 8 (child z i) (f ∘ put i) A):
    PartialPrefix 3 3 4 (child z i) (f ∘ put i) A ∧
    ∃x<3^3,f (put i x)=A ∧ 57≤need 3 3 4 (child z i) x:=by
  obtain ⟨o,S⟩:=P.solid
  have H:=G.good.restrict i
  have K:=nine_gain G W S U
  have V:PartialPrefix 3 2 3 (localz z i o) (localf f i o) A:=
    fun x X E y Y D=>(pow_dvd_pow _ (by decide:3≤4)).trans (K.share x X E y Y D)
  have T:=G.center (first_busy P) S (W i A)
  have J:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A:=by
    apply Peak.gather H.lip T V
    · rw [full_size S];decide
    rw [full_size S]
    exact fun r R x X D=>lt_of_le_of_lt (U r R x X D) (by decide)
  obtain ⟨x,X,E,F₁⟩:=Reserve.start (k:=1) (b:=3) (D:=4) (H.restrict o) K S
  have L:=Groups.price_step H.lip J (i:=o) X E 3
  have Y:groupSize 3 3 (f ∘ put i) A=15:=P.a
  rw [full_size S,Y] at L
  refine ⟨J,put o x,put_lt o X,E,?_⟩
  norm_num only [Reserve.penalty,ite_true,ite_false,Nat.reduceAdd,Nat.reducePow,localz] at *
  omega

theorem first81 (G:Ferry.Stage z f) (W:Orchard.Mixed 3 f) (P:Pattern f i A B C)
    (U:Roomy 4 3 26 z f A):∃x<3^4,f x=A ∧ 189≤need 4 3 4 z x:=by
  obtain ⟨V,x,X,D,J⟩:=first27 G W P (U.down G.good.lip (by decide) i)
  have K:PartialPrefix 3 3 3 (child z i) (f ∘ put i) A:=
    fun u Y E v Z Q=>(pow_dvd_pow _ (by decide:3≤4)).trans (V u Y E v Z Q)
  have E:PartialPrefix 3 4 4 z f A:=by
    apply gather_limited (m:=3) (b:=3) (k:=15) (j:=9) (c:=57) (q:=26) (R:=18)
      G.good.lip (agree_digit G.tint A) K X D P.a (first_bound P) U J
    · exact G.budget.three (put_lt i X)
    · decide
    decide
  have L:=Groups.price_step G.good.lip E (i:=i) X D 3
  have Y:groupSize 3 3 (f ∘ put i) A=15:=P.a
  rw [(total4 P).1,Y] at L
  norm_num only [Nat.reduceAdd] at L
  exact ⟨put i x,put_lt i X,D,by omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
