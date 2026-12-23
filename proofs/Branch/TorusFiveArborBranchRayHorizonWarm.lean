import TorusFiveArborBranchRayHorizonTable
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

theorem incline (G:Basin z g) (U:∀l:F,matrix g 2 l A=4)
    (R:r≠0) (L:∀x<3^3,g x=A → load 3 4 r z x<4)
    (X:x<3^3) (C:g x=A) (Y:y<3^3) (V:g y=A):
    let c:=tint 3 4 z
    c y=c x ∨ c y-c x=(-r)*((y:F)-x):=by
  intro c
  by_cases J:(y:F)=x
  · exact .inl (Confluence.bright G U X C Y V J)
  have P:=Zebra.track_load G.color X C r
  have K:c y-c x≠r*((y:F)-x):=by
    intro E
    have B:Zebra.pocket 2 g A (y:F) ⊆Zebra.track 2 g c A r x:=by
      intro w W
      obtain ⟨W₁,W₂,W₃⟩:=Zebra.pocket_info W
      have T:c w=c y:=Confluence.bright G U Y V W₁ W₂ W₃
      exact mem_filter.mpr ⟨mem_range.mpr W₁,W₂,by rw [W₃];exact J,by rw [T,W₃,E]⟩
    have M:=card_le_card B
    rw [Zebra.pocket_size,U] at M
    unfold c at M
    exact (L x X C).not_ge (M.trans P)
  by_cases E:c y=c x
  · exact .inl E
  let s:=(c y-c x)/((y:F)-x)
  have M:s≠0:=div_ne_zero (sub_ne_zero.mpr E) (sub_ne_zero.mpr J)
  have V₁:=div_mul_cancel₀ (c y-c x) (sub_ne_zero.mpr J)
  rcases (show ∀r s:F,r≠0 → s≠0 → s=r ∨ s= -r by decide) r s R M with W|W
  · exact (K ((congrArg (fun t:F=>t*((y:F)-x)) W.symm).trans V₁).symm).elim
  exact .inr ((congrArg (fun t:F=>t*((y:F)-x)) W.symm).trans V₁).symm

theorem warm (G:Basin z g) (U:∀l:F,matrix g 2 l A=4)
    (R:r≠0) (L:∀x<3^3,g x=A → load 3 4 r z x<4) (Q:Ray 3 4 z g A (-r)):
    PartialPrefix 3 3 5 z g A:=by
  intro x X C y Y V
  have T:=agree_digit G.color A
  apply equal_tint (T _ X C _ Y V)
  let c:=tint 3 4 z
  by_contra K
  have E:c y-c x=(-r)*((y:F)-x):=(incline G U R L X C Y V).resolve_left K
  have J (v:ℕ) (W:v<3^3) (U₁:g v=A):c v-c x=(-r)*((v:F)-x):=by
    rcases incline G U R L X C W U₁ with F₁|F₁
    · rcases incline G U R L Y V W U₁ with F₂|F₂
      · exact (K (F₂.symm.trans F₁)).elim
      change c v-c y=_ at F₂
      linear_combination E+F₂
    exact F₁
  have P:=Q.screen T ((range (3^3)).filter fun v=>g v=A)
  have M:groupSize 3 3 g A≤3^2:=by
    apply P
    · intro u W
      obtain ⟨Y,Z⟩:=mem_filter.mp W
      exact ⟨mem_range.mp Y,Z⟩
    intro u W v W'
    obtain ⟨H₁,H₂⟩:=mem_filter.mp W
    obtain ⟨N₁,N₂⟩:=mem_filter.mp W'
    change c v-c u=_
    linear_combination J v (mem_range.mp N₁) N₂ - J u (mem_range.mp H₁) H₂
  rw [matrix_sum,sumcol,U,U,U] at M
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Horizon
