import TorusFiveArborBranchRayFrostlineFilled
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

theorem Focus.low (G:Focus z f i h o A):
    ∃x<3^2,f (put i (put h x))=A ∧ 9≤need 2 3 4 (child (child z i) h) x:=by
  let Z:=child (child z i) h
  let g:=(f ∘ put i) ∘ put h
  let B:=tint 3 3 Z (put o 0)
  have P:=(G.row.join_three G.nine G.solid G.active).2
  have K:PartialPrefix 3 1 3 (child Z o) (g ∘ put o) A:=
    fun _ X _ _ Y _=>(pow_dvd_pow _ (by decide:3≤6)).trans (P _ X _ Y)
  have E:Fixed 1 3 Z g A o B:=pin (G.row.down G.nine h).good.lip G.agree K
    (by decide:0<3^1) (G.solid _ (by decide))
  have V:Solid 3 1 (Confluence.mark 3 Z g A B ∘ put o) 0:=by
    intro x X
    exact (Confluence.marked _ _ _ _ _ _).mpr ⟨G.solid _ X,E _ X (G.solid _ X)⟩
  obtain ⟨x,X,L⟩:=price_all (b:=2) (G.row.down G.nine h).good P V
    (Confluence.nested G.agree B) rfl
  exact ⟨put o x,put_lt o X,G.solid _ X,(Nat.le_add_right _ _).trans L⟩

theorem Focus.missing (G:Focus z f i h o A) (K:matrix (f ∘ put i) 2 h A=5)
    (U:14≤matrix f 3 i A) (R:r≠0) (Y:Matrix.rays (matrix f 3) i A (-r)=0):False:=by
  obtain ⟨M,N,_⟩:=G.single K.ge (by omega) R Y
  have P:=(G.row.join_three G.nine G.solid G.active).2
  have T:PartialPrefix 3 1 3 (child (child (child z i) h) o)
      (((f ∘ put i) ∘ put h) ∘ put o) A:=
    fun _ X _ _ Y _=>(pow_dvd_pow _ (by decide:3≤6)).trans (P _ X _ Y)
  have Z:∀x<3^3,(f ∘ put i) x=A → load 3 3 r (child z i) x≤3:=by
    intro x X C
    have :=Peak.limit G.layer.good G.layer.tint (i:=i) (A:=A) R X C
    omega
  by_cases L:PartialPrefix 3 2 4 (child (child z i) h) ((f ∘ put i) ∘ put h) A
  · obtain ⟨x,X,C,D⟩:=G.price L
    have :=fee_three G K.ge
    have :=ray_tail G.row.good.lip (agree_digit G.row.tint A) (i:=h) X C rfl 3
    have :=limit_row G.layer (i:=i) (put_lt h X) C
    simp only [Nat.reduceAdd] at *
    omega
  have W:=mt (Peak.gather (Lip.sub G.row.good.lip h) G.agree T
    (lt_of_lt_of_le (by decide:0<3) G.strong)) L
  push Not at W
  obtain ⟨s,S,x,X,C,D⟩:=W
  have E:3≤load 2 3 s (child (child z i) h) x:=le_trans G.strong D
  have Q:s=-r:=by
    rcases (show ∀r s:F,r≠0 → s≠0 → s=r ∨ s=-r by decide) r s R S with rfl|U₁
    · have :=Z _ (put_lt h X) C
      rw [load_step G.row.good.lip] at this
      omega
    exact U₁
  rw [Q] at E
  have V:=filled G.row G.agree K.ge R Z X C E
  obtain ⟨y,Y₁,D₁,L₁⟩:=G.low
  have :=Groups.price_step G.row.good.lip V (i:=h) Y₁ D₁ 3
  have :=limit_row G.layer (i:=i) (put_lt h Y₁) D₁
  unfold matrix at *
  simp only [Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
