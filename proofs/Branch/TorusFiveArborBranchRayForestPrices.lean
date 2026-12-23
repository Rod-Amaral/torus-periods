import TorusFiveArborBranchRayForestSecond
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

theorem second81 (G:Ferry.Stage z f) (W:Orchard.Mixed 3 f) (P:Pattern f i A B C)
    (U:Roomy 4 3 17 z f B):∃x<3^4,f x=B ∧ 174≤need 4 3 4 z x:=by
  obtain ⟨l,I⟩:∃l:F,i≠l:=⟨i+1,by simp⟩
  obtain ⟨_,E,Z⟩:=P.off _ I
  have K:=uniform6 G W E
  have L (o:F):busy (matrix (f ∘ put l) 2) o B:=by
    apply common_busy _ P.ab P.ac P.bc
    intro v _
    obtain ⟨u,w,I,J,K₁⟩:∃u w:F,v≠u ∧ v≠w ∧ u≠w:=
      ⟨v+1,v-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) v⟩
    have H:matrix f 3 l C=matrix (f ∘ put l) 2 v C+
        (matrix (f ∘ put l) 2 u C+matrix (f ∘ put l) 2 w C):=sum_total _ _ _ I J K₁
    have :=total (f ∘ put l) 2 v P.ab P.ac P.bc
    have :=K v
    omega
  have V:Roomy 3 2 8 (child z l) (f ∘ put l) B:=by
    have Q:busy (matrix f 3) l B:=common_busy _ P.ab P.ac P.bc
      (fun j _=>lt_of_lt_of_le (by decide) (first_bound P j))
    exact fun r R x X D=>Nat.le_of_lt_succ (G.margin Q R X D)
  obtain ⟨y,Y,D⟩:=Wave.present_iff.mpr (show 0<groupSize 3 3 (f ∘ put i) A
    from lt_of_lt_of_eq (by decide) P.a.symm)
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr P.ab.symm) (sub_ne_zero.mpr I.symm)
  have F₁:Ray 3 2 (child z l) (f ∘ put l) B r:=projected G.good G.tint I Y R
    (by change f (put i y)=A at D;rw [D];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm)
  obtain ⟨M,x,X,D₁,Q⟩:=second27 (G.good.restrict l) (G.tint.down G.good.lip l)
    E K L R F₁ V (U.down G.good.lip (by decide) l)
  have N:PartialPrefix 3 4 4 z f B:=by
    apply Peak.gather G.good.lip (agree_digit G.tint B) (lower_prefix M (by decide:3≤4))
    · exact lt_of_lt_of_eq (by decide) E.symm
    change ∀r:F,r≠0 → ∀x<3^4,f x=B → load 4 3 r z x<matrix f 3 l B
    rw [E]
    exact fun r R x X C=>lt_of_le_of_lt (U r R x X C) (by decide)
  have J:=Groups.price_step G.good.lip N (i:=l) X D₁ 3
  have E₁:groupSize 3 3 (f ∘ put l) B=18:=E
  rw [(total4 P).2.1,E₁] at J
  norm_num only [Nat.reduceAdd] at J
  exact ⟨put l x,put_lt l X,D₁,by omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
