import TorusFiveArborBranchRayHarborCounts
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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

theorem two (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (S:Solid 3 m ((f ∘ put i) ∘ put o) A) (P:Prefix 3 m d (localz z i o))
    (I:i≠l) (K:A-B=r*(i-l)) (R:r≠0) (W:3^m<matrix f (m+1) l B) (L:2≤m):
    ∃q q':ℕ,(q:F)=r ∧ (q':F)=r ∧ ¬(3:ℤ)^2∣(q':ℤ)-q ∧
      FlatView 3 m d q 2 (localz z i o) ∧ FlatView 3 m d q' 2 (localz z i o):=by
  have C:0<3^m:=by positivity
  obtain ⟨y,Y,B₁⟩:=Wave.present_iff.mpr (C.trans W)
  have X:=put_lt o C
  obtain ⟨E,F₁⟩:=aim T X Y (I:=i) (L:=l) (S _ C) B₁ K I.symm
  obtain ⟨q,_,U,F₂⟩:=Sector.extend E F₁ (by omega:0<m+2)
  obtain ⟨w,W₁,B₂,V₁⟩:=Floe.enough H I.symm (q:=q) (by rw [U];exact R) X W d
  obtain ⟨E',F'⟩:=aim T X W₁ (I:=i) (L:=l) (S _ C) B₂ K I.symm
  obtain ⟨q',_,U',F₃⟩:=Sector.extend E' F' (by omega:0<m+2)
  exact ⟨q,q',U,U',separate F₃ V₁,local_view H P (put_lt l Y) E (by rw [U];exact R) C L F₂,
    local_view H P (put_lt l W₁) E' (by rw [U'];exact R) C L F₃⟩

theorem clear (H:Feasible 3 3 n z) (E:Tint 3 3 d z g) (R:r≠0)
    (P:FlatView 3 3 d q 2 z) (P':FlatView 3 3 d q' 2 z)
    (Q:(q:F)=r) (Q':(q':F)=r) (N:¬(3:ℤ)^2∣(q':ℤ)-q)
    (W:∀x<3^3,load 3 d r z x≤5):Prefix 3 3 (d+1) z:=by
  have V (t u:F) (Y:0<matrix g 2 t u):4≤matrix g 2 t u:=by
    obtain ⟨x,X,D⟩:=Wave.present_iff.mpr Y
    have L:=W _ (put_lt t X)
    rw [load_step H.lip] at L
    have J:=cross_two E (i:=t) (A:=u) X D r
    change matrix g 2 (t+1) (u+r)+matrix g 2 (t-1) (u-r)≤_ at J
    have A₁:=Harbor.row P E Q t u
    rw [Matrix.rays] at A₁
    norm_num only [Nat.reducePow,Nat.reduceAdd] at A₁
    omega
  let u:=g (put (0:F) 0)
  have D:0<matrix g 2 0 u:=Wave.present_iff.mp ⟨0,by decide,rfl⟩
  have M:matrix g 2 0 u=9:=by
    apply Glass.clear_sum _ (V _ _ D) (V _ _) (V _ _) (Harbor.congruent P P' Q Q' N E D)
    have J:=Harbor.row P E Q 0 u
    rw [Matrix.rays] at J
    simp only [zero_add,zero_sub,Nat.reduceAdd,Nat.reducePow] at J ⊢
    omega
  have S:Solid 3 2 (g ∘ put 0) u:=Groups.enough M.ge
  have A₁:=Matrix.one_color H E ⟨r,R,fun x X=>lt_of_le_of_lt (W x X) (by decide)⟩ S
  exact fun x X y Y=>(E.diff X Y).mp ((A₁ x X).trans (A₁ y Y).symm)
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
