import TorusFiveArborBranchRayGaleConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Guyot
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

theorem core (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:9<matrix f 3 l B) (E:Tint 3 3 3 (child z i) g)
    (W:0<matrix g 2 o α):matrix g 2 o α=9:=by
  have D:=congruent G.good G.tint S I K R (by norm_num only [Nat.reduceAdd];omega) E (by decide) (covers P) W
  have J:9<Matrix.rays (matrix f 3) i A r:=by
    obtain ⟨h,J,L⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I L.symm J.symm,show A+r*(l-i)=B by rw [←K];ring]
    omega
  have V (t u:F) (Y:0<matrix g 2 t u):4≤matrix g 2 t u:=by
    have :=cell_cost G.good G.tint S R (by norm_num only [Nat.reduceAdd];omega) E Y
    norm_num only [Nat.reduceAdd] at this
    omega
  apply clear_sum _ (V _ _ W) (V _ _) (V _ _) D
  have :=line_eq G.good G.tint S R (by norm_num only [Nat.reduceAdd];omega) E o α
  rw [Matrix.rays] at this
  omega
theorem limit (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (U:A≠B):matrix f 3 l B≤9:=by
  by_contra! L
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have H:=G.good.restrict i
  have E:=next_tint G.good.lip G.tint S
  let g:=tint 3 4 z ∘ put i
  have V (x:ℕ) (X:x<3^3):load 3 3 r (child z i) x≤5:=by
    have M:=Peak.limit G.good G.tint R (i:=i) (A:=A) X (S _ X)
    obtain ⟨h,J,N⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I N.symm J.symm,show A+r*(l-i)=B by rw [←K];ring] at M
    norm_num only [Nat.reducePow,Nat.reduceAdd] at M
    omega
  let u:=g (put (0:F) 0)
  have D:0<matrix g 2 0 u:=Wave.present_iff.mp ⟨0,by decide,rfl⟩
  have P:Solid 3 2 (g ∘ put 0) u:=Groups.enough (core G S I K R L E D).ge
  have A₁:=Matrix.one_color H E ⟨r,R,fun x X=>lt_of_le_of_lt (V x X) (by decide)⟩ P
  have C:Prefix 3 3 4 (child z i):=
    fun x X y Y=>(E.diff X Y).mp ((A₁ x X).trans (A₁ y Y).symm)
  have F₁ (o:F):Silent 3 1 4 (localz z i o):=by
    have M:=C.down H.lip o
    apply prefixSilent (H.restrict o) M R
    apply M.gap (H.restrict o).lip
    intro x X
    have K:=V _ (put_lt o X)
    rw [load_step H.lip] at K
    norm_num only [Nat.reducePow,Nat.reduceAdd,localz] at K ⊢
    omega
  have X₁:Solid 3 3 g u:=A₁
  have Y:Gain 3 3 (child z i) g u:=by
    refine ⟨fun x X _ y Y _=>(pow_dvd_pow _ (by decide:3≤4)).trans (C x X y Y),fun o=>?_⟩
    exact gain_of_silent (H.restrict o) (fun x X d K=>F₁ o x X d (by omega))
  obtain ⟨x,X,_,W⟩:=Reserve.start (k:=2) (b:=4) (D:=3) H Y X₁
  have :=(G.budget.down G.good (prefix_tint G.tint) i).three X
  norm_num [Reserve.penalty] at W this
  omega

theorem rays (G:Cup 2 3 3 5 z f)
    (S:Solid 3 3 (f ∘ put i) A) (R:r≠0):
    Matrix.rays (matrix f 3) i A r≤9:=by
  have I:i≠i+1:=by simp
  have J:i≠i-1:=Ne.symm (by simp)
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  have E:A≠A+r:=by simpa using R
  have F₁:A≠A-r:=Ne.symm (by simpa using R)
  have W:A+r≠A-r:=(show ∀x r:F,r≠0→x+r≠x-r by decide) _ _ R
  rw [Matrix.rays]
  by_cases L:0<matrix f 3 (i+1) (A+r)
  · have X:=G.single (by decide) S I E F₁ W L J K
    norm_num only [Nat.reduceAdd] at X
    have :=Guyot.limit G S I E
    omega
  have :=Guyot.limit G S J F₁
  omega

theorem mass63 (G:Cup 2 3 3 5 z f) (S:Solid 3 3 (f ∘ put i) A):
    63≤groupSize 3 4 f A:=by
  have I:i≠i+1:=by simp
  have J:i≠i-1:=Ne.symm (by simp)
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  have D:=rays G S one_ne_zero
  have E:=rays G S (by decide:(-1:F)≠0)
  have X:=charges f A 3 I J K
  have Z:matrix f 3 i A=27:=full_size S
  rw [sum_total _ _ _ I J K]
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Guyot
