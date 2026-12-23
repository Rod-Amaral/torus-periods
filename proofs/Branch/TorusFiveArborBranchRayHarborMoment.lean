import TorusFiveArborBranchRayHarborUniform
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

theorem first (P:FlatView p m d q 2 z) (P':FlatView p m d q' 2 z)
    (Q:(q':ZMod p)=q) (N:¬(p:ℤ)^2∣(q':ℤ)-q) (S:V⊆range (p^m))
    (M:∀y∈V,Meets p d q z x y 1) (K:V.card=p*p^(m-2)):
    ∑ y∈V,((y:ZMod p)-x)=0:=by
  have E:(p:ℤ)∣(q':ℤ)-q:=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa using Q.symm
  have M' (y:ℕ) (Y:y∈V):Meets p d q' z x y 1:=
    Sheaf.alter (M y Y) (j:=0) (k:=1) (by simp) (by rwa [pow_one]) rfl
  obtain ⟨X,L⟩:=E
  have X₀:(X:ZMod p)≠0:=by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro D
    apply N
    rw [L,pow_two]
    exact mul_dvd_mul_left _ D
  have A:=(Moment.moment V _ (uniform P' S M' K) 1).trans
    (Moment.moment V _ (uniform P S M K) 1).symm
  simp only [pow_one] at A
  rw [sum_congr rfl (fun y Y=>affine (M y Y) L),sum_sub_distrib,←mul_sum,
    sub_eq_self] at A
  exact (mul_eq_zero.mp A).resolve_left X₀

theorem reach (P:FlatView p m d q 2 z) (S:V⊆range (p^m))
    (M:∀y∈V,Meets p d q z x y 1):
    V.card≤p*p^(m-2):=by
  let L:=Tide.trit p d q 0 z x
  have T (u:ZMod p):#(V.filter (fun y=>L y=u))≤p^(m-2):=by
    rcases (V.filter (fun y=>L y=u)).eq_empty_or_nonempty with D|⟨y,Y⟩
    · simp [D]
    obtain ⟨Y,E⟩:=mem_filter.mp Y
    rw [←E]
    exact fibres P S M y Y
  have A:=sum_le_sum (s:=univ) (fun u _=>T u)
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _=>mem_univ _),
    sum_const,card_univ,ZMod.card,smul_eq_mul] at A
  exact A
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
