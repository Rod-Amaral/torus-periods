import TorusFiveArborBranchRayGaleThin
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gale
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

structure Panel (δ m n:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop where
  good:Feasible 3 (m+1) n z
  tint:Tint 3 (m+1) m z f
  binary:Binary (m+1) f A B
  ne:A≠B
  mixed:Mixed A m f
  shelter:3^m<groupSize 3 (m+1) f A→Shelter m m δ z f A

theorem Panel.down (G:Panel δ (m+2) (n+1) z f A B) (i:F):
    Panel δ (m+1) n (child z i) (f ∘ put i) A B:=by
  refine ⟨G.good.restrict i,G.tint.down G.good.lip i,G.binary.down i,G.ne,G.mixed.down i,?_⟩
  intro Q
  have P:=G.shelter (G.mixed.rise Q)
  have W:=G.mixed.flip G.binary G.ne
  constructor
  · exact P.shield.down G.good G.tint (Visible.of_common G.ne (fun l _=>(W.down l).find))
  · obtain ⟨y,Y,C⟩:=(W.down (i+1)).find
    exact P.openAt.step G.good G.tint ⟨i+1,by simp,y,Y,fun E=>G.ne (E.symm.trans C)⟩
  intro _
  apply (P.rich (by omega)).down G.good G.tint G.ne Q
  exact fun l _ j=>((W.down l).down j).count.1

def Limit (δ m R:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop :=
  ∀d:ℕ,m<d→d<δ→∀r:F,r≠0→∀x<3^(m+1),f x=A→load (m+1) d r z x<R

theorem Limit.down (M:Limit δ (m+1) R z f A)
    (G:Panel δ (m+1) n z f A B)
    (L:R≤3*q) (Q:∀l:F,groupSize 3 (m+1) (f ∘ put l) A<3*q) (i:F):
    Limit δ m q (child z i) (f ∘ put i) A:=by
  intro d K W r P x X C
  by_cases E:d=m+1
  · subst d
    have H:=Duet.reset (i:=i) (q:=3*q-1) G.binary G.ne G.good G.tint (fun l _=>by
      have :=Q l;omega)
    have :=H.bound x X C r P
    have :=Q i
    omega
  have Y:=M _ (by omega) W r P _ (put_lt i X) C
  rw [load_step G.good.lip] at Y
  omega
theorem Limit.dominate (M:Limit δ m R z f A) (H:Lip 3 z)
    (T:Tint 3 (m+1) m z f) (J:m<δ)
    (Z:PartialPrefix 3 m δ (child z l) (f ∘ put l) A)
    (Q:R≤groupSize 3 m (f ∘ put l) A) (P:0<R):
    PartialPrefix 3 (m+1) δ z f A:=by
  obtain ⟨y,Y⟩:=card_pos.mp (P.trans_le Q)
  obtain ⟨U,B₁⟩:=mem_filter.mp Y
  have B₂:=mem_range.mp U
  suffices K:∀d:ℕ,m<d→d≤δ→PartialPrefix 3 (m+1) d z f A from K δ J le_rfl
  intro d L
  induction d,L using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d L ih=>
    intro W x X C v V E
    have B₃ (x:ℕ) (X:x<3^(m+1)) (C:f x=A):(3:ℤ)^(d+1)∣z (put l y)-z x:=by
      obtain ⟨i,u,U₁,rfl⟩:=breakdown X
      by_cases O:l=i
      · subst i
        rw [dy H,pow_succ']
        exact mul_dvd_mul_left _ ((pow_dvd_pow _ (show d≤δ by omega)).trans (Z _ U₁ C _ B₂ B₁))
      by_contra D₁
      obtain ⟨r,R₁,F₁⟩:=slope (ih (by omega)) O U₁ B₂ C B₁ D₁
      have K₁:=Halves.mass_cost O U₁ B₂ B₁ Z (by omega) F₁ H
      exact (M d L W r R₁ _ X C).not_ge (Q.trans K₁)
    have D₁:=dvd_sub (B₃ _ X C) (B₃ _ V E)
    rwa [sub_sub_sub_cancel_left] at D₁


end Torus.Pencil.Arbor.Depth.BranchRay.Gale
