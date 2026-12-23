import TorusFiveArborBranchRayGladeBinary
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glade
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

theorem coverage_bound (K:k≤b+1) (l:ZMod p) (φ:ℕ→ZMod p) (v:ZMod p):
    groupSize p b (φ ∘ put l) v ≤ Reciprocal.coverage p k (Reciprocal.painted b l φ v)*p^(b+1-k):=by
  let V:=Reciprocal.painted b l φ v
  let t:=fun x:ℕ=>x%p^k
  have E:V.card=groupSize p b (φ ∘ put l) v:=by
    unfold V Reciprocal.painted Reciprocal.row
    rw [filter_image,card_image_of_injective _ (put_injective l)]
    rfl
  change _≤(V.image t).card*_
  rw [←E,card_eq_sum_card_image t V,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro u U
  obtain ⟨x,_,rfl⟩:=mem_image.mp U
  have P:(V.filter (fun y=>t y=t x))⊆(range (p^(b+1))).filter
      (fun y:ℕ=>(p:ℤ)^k∣(y:ℤ)-x):=by
    intro y Y
    obtain ⟨Z,L⟩:=mem_filter.mp Y
    refine mem_filter.mpr ⟨mem_range.mpr (Reciprocal.row_mem.mp (mem_filter.mp Z).1).1,?_⟩
    rw [←Nat.cast_pow,←Nat.modEq_iff_dvd]
    exact Eq.symm L
  exact (card_le_card P).trans (Tree.residue_size K x).le

theorem limit (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (O:OpenTips 4 g) (I:i≠l) (U:A≠B):matrix f 5 l B≤81:=by
  by_contra! L
  have P:9<Reciprocal.coverage 3 4 (Reciprocal.painted 5 l f B):=by
    have :=coverage_bound (b:=5) (k:=4) (by decide) l f B
    unfold matrix at L
    norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceSub] at *
    omega
  obtain ⟨u,v,J,D⟩:=(Passage.exterior H T S Q O).resolve_right (by
    obtain ⟨h,K,W⟩:=Torus.Pencil.Trio.other I
    obtain ⟨C,E,N⟩:=Torus.Pencil.Trio.other U
    have :=sum_total f 5 A I W.symm K.symm
    have :=Ferry.total f 5 l U N.symm E.symm
    have :=Ferry.total f 5 h U N.symm E.symm
    have :=Ferry.total f 5 i U N.symm E.symm
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    omega)
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have M:0<Matrix.rays (matrix f 5) i A r:=by
    obtain ⟨h,J,N⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I N.symm J.symm,←K,add_sub_cancel]
    omega
  have E:=small_cells H T S I U P Q J D
  obtain ⟨_,u,v,w,X,Y,Z,E₁,F₁,F₂⟩:=Passage.several H T S Q O
  have V:=absent (fun j=>E j w) (fun j=>Passage.triangle H T S Q R M j w) F₂
  have N:=Foray.line_eq H T S R M Q
  have :=spread (fun j=>E j u) (one_sign R N X Y Z V)
  have :=spread (fun j=>E j v) (one_sign R N X.symm Z Y V)
  have :=label_total g 5 X Y Z
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Glade
