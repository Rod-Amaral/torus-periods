import TorusFiveArborBranchRayGuyotVary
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

/-- A translated projection has small fibres at a given residue precision. -/
def FlatView (p m d q s:ℕ) (z:ℕ→ℤ):Prop:=
  ∀ x:ℕ, x<p^m → ∀U:Finset ℕ,U⊆range (p^m)→
    (∀y∈U,Meets p d q z x y s)→U.card≤p^(m-s)

theorem local_view (H:Feasible 3 (m+2) n z) (P:Prefix 3 m d (localz z i o))
    (W:w<3^(m+2)) (E:Exact 3 0 ((put i (put o x):ℤ)-w))
    (R:(q:F)≠0) (X:x<3^m) (L:2≤m)
    (Q:fits 3 (m+2) d q ((put i (put o x):ℤ)-w) (z (put i (put o x))-z w)):
    FlatView 3 m d q 2 (localz z i o):=by
  intro y Y U S D
  have V:(↑(3:ℕ):ℤ)^2∣(put i (put o y):ℤ)-put i (put o x):=by
    rw [dx,dx,pow_two,←mul_assoc]
    exact dvd_mul_right _ _
  have M:fits 3 2 d q ((put i (put o y):ℤ)-put i (put o x))
      (z (put i (put o y))-z (put i (put o x))):=by
    rw [fits,Int.modEq_iff_dvd]
    apply dvd_sub
    · rw [add_comm,pow_add,mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right V _)
    rw [dy H.lip,dy (Lip.sub H.lip i),←mul_assoc,←pow_two,pow_add]
    exact mul_dvd_mul_left _ (P x X y Y)
  have E₁:Exact 3 0 ((put i (put o y):ℤ)-w):=by
    refine ⟨by simp,fun R=>E.2 ?_⟩
    simpa only [sub_sub_sub_cancel_left] using dvd_sub R ((pow_dvd_pow _ (by decide:1≤2)).trans V)
  have Z:fits 3 2 d q ((put i (put o y):ℤ)-w) (z (put i (put o y))-z w):=by
    simpa only [fits,←mul_add,sub_add_sub_cancel] using Int.ModEq.add M (BranchRay.trim Q (by omega:2≤m+2))
  obtain ⟨u,_,A₁,Z₁⟩:=Sector.extend E₁ (one_digit rfl (BranchRay.trim Z (by decide:1≤2))) (by omega:0<m+2)
  have V₁:=Sector.precise E₁ Z (BranchRay.trim Z₁ (by omega:2≤m+2))
  have B:=Bound.down (Lip.sub H.lip i) (anchor_limit H W E₁ (by rw [A₁];exact R) Z₁)
  exact B 0 L U S (fun v V=>⟨by simp,change_slope (j:=0) (by simp) (D v V) V₁⟩)

end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
