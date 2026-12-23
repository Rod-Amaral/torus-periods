import TorusFiveArborBranchRayHorizonRidge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Horizon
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
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak

/- A projected group of 27 under the relaxed charge ceiling cannot
    have a column congruent to one modulo three. -/
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

theorem finite_mod:∀a∈Matrix.labels,∀b∈Matrix.labels,∀c∈Matrix.labels,
    let M:=Peak.field3 a b c
    (lit M 1 ∨ lit M 2) → tiny M → ∀u:F,sumcol M u%3≠1:=by decide +kernel

structure Flex (z:ℕ→ℤ) (g:ℕ→F):Prop where
  good:Feasible 3 3 11 z
  color:Tint 3 3 3 z g
  low:∀y<3^3,need 3 3 4 z y≤28
  ray:∃q:ℕ,(q:F)≠0 ∧ FlatView 3 3 3 q 2 z
  room:Room 3 2 3 z

theorem Flex.mixed (G:Flex z g) (i A:F):¬Solid 3 2 (g ∘ put i) A:=by
  intro S
  have E:=Matrix.one_color G.good G.color G.room S
  apply Summit.forbid G.good (fun y Y=>(G.low _ Y).trans (by decide))
  exact fun _ X _ Y=>(G.color.diff X Y).mp ((E _ X).trans (E _ Y).symm)

theorem Flex.no_three (G:Flex z g) (i h A:F) (Q:3≤matrix (g ∘ put i) 1 h A):False:=by
  have S:Solid 3 1 ((g ∘ put i) ∘ put h) A:=Groups.enough Q
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have V:=H.restrict h
  have P:Prefix 3 1 2 (child (child z i) h):=
    fun x X y Y=>((T.down H.lip h).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨l,L,w,W,C⟩:=Peak.beyond_three (G.mixed i A) S
  have Z:=Peak.mono V P ((T.open_at H L W C).fill S)
  obtain ⟨y,Y,U⟩:=Peak.triple V Z (Peak.drop_room H.lip (Peak.drop_room G.good.lip G.room i) h)
  have D:=Forge.ignore_cross H.lip 1 y 3 4 h
  have E:=Groups.price_step G.good.lip (agree_digit G.color A) (i:=i) (put_lt h Y) (S _ Y) 3
  have K:=G.low _ (put_lt i (put_lt h Y))
  obtain ⟨q,R,M⟩:=G.ray
  have F₁:=Harbor.row M G.color rfl i A
  have I:0<matrix g 2 i A:=Wave.present_iff.mp ⟨_,put_lt h Y,S _ Y⟩
  have J:=Matrix.rays_bound G.good G.color I (neg_ne_zero.mpr R)
  have X:=Passage.full_sums g A i 2
  have B:3≤matrix g 2 i A:=by
    change 3≤groupSize 3 2 (g ∘ put i) A
    rw [row_sum (i:=h) 1 _ _ zero_ne_one]
    exact Q.trans (Nat.le_add_right _ _)
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) (q:F) R with V₁|V₁
  · rw [V₁] at F₁ J
    rw [show -(1:F)=2 by decide] at J
    omega
  rw [V₁] at F₁ J
  rw [show -(2:F)=1 by decide] at J
  omega

theorem Flex.residue (G:Flex z g) (u:F):groupSize 3 3 g u%3≠1:=by
  have K (i:F):Matrix.label (matrix g 2 i)∈Matrix.labels:=
    (Peak.table (G.good.restrict i) (G.color.down G.good.lip i)
     (fun h A Q=>False.elim (G.no_three i h A Q))).1
  have P:=finite_mod _ (K 0) _ (K 1) _ (K 2)
  rw [Peak.decode] at P
  obtain ⟨q,R,U⟩:=G.ray
  have X:lit (matrix g 2) (q:F):=fun u=>Harbor.row U G.color rfl 0 u
  rw [matrix_sum g 2]
  apply P _ _ u
  · rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) _ R with W|W
    · exact .inl (W ▸ X)
    exact .inr (W ▸ X)
  exact fun _ _ I=>⟨Matrix.rays_bound G.good G.color I one_ne_zero,
    Matrix.rays_bound G.good G.color I (by decide:(2:F)≠0)⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Horizon
