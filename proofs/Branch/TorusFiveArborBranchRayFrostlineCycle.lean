import TorusFiveArborBranchRayFrostlineCapacity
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

theorem onward (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0)
    (D:B-A=r*(l-i)) (E:C-A=r*(h-i))
    (X:0<stripe (m+1) f (lifted d r z) A i α) (W:α+β+γ=0):
    stripe (m+1) f (lifted d r z) B l β+stripe (m+1) f (lifted d r z) C h γ≤3^m:=by
  obtain ⟨x,U⟩:=card_pos.mp X
  obtain ⟨U,P⟩:=mem_filter.mp U
  obtain ⟨V,Y,Z⟩:=pocket_info U
  let e:=(β-α)/(l-i)
  have D₁:β-α=e*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have E₁:γ-α=e*(h-i):=by
    rw [show h-i=-(l-i) by
      exact (show ∀i l h:F,i≠l → i≠h → l≠h → h-i=-(l-i) by decide) i l h I J K,mul_neg,←D₁]
    exact (show ∀a b c:F,a+b+c=0 → c-a=-(b-a) by decide) α β γ W
  let q:=r.val+3*e.val
  have N:(q:F)≠0:=by simpa [q,show (3:F)=0 by decide] using R
  rw [stripe,stripe,←card_union_of_disjoint]
  · apply capacity (q:=q) H V N
    intro y W
    rcases mem_union.mp W with W|W
    · obtain ⟨S,G⟩:=mem_filter.mp W
      obtain ⟨L,F₀,F₁⟩:=pocket_info S
      refine ⟨L,⟨by simp,?_⟩,fine T V L (r:=r) (α:=e) (by rwa [F₀,Y,F₁,Z]) (by rwa [G,P,F₁,Z])⟩
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,Z,F₁]
      exact I
    obtain ⟨S,G⟩:=mem_filter.mp W
    obtain ⟨L,F₀,F₁⟩:=pocket_info S
    refine ⟨L,⟨by simp,?_⟩,fine T V L (r:=r) (α:=e) (by rwa [F₀,Y,F₁,Z]) (by rwa [G,P,F₁,Z])⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,Z,F₁]
    exact J
  exact disjoint_left.mpr fun _ X Y=>K ((pocket_info (mem_filter.mp X).1).2.2.symm.trans
    (pocket_info (mem_filter.mp Y).1).2.2)

def Cyclic (N:ℕ) (u v w:F→ℕ):Prop:=
  ∀a b c:F,a+b+c=0 → (0<u a → v b+w c≤N) ∧ (0<v b → u a+w c≤N) ∧ (0<w c → u a+v b≤N)

theorem cycle (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0)
    (D:B-A=r*(l-i)) (E:C-A=r*(h-i)):
    Cyclic (3^m) (stripe (m+1) f (lifted d r z) A i) (stripe (m+1) f (lifted d r z) B l)
      (stripe (m+1) f (lifted d r z) C h):=by
  intro a b c W
  refine ⟨fun X=>onward H T I J K R D E X W,?_,?_⟩
  · intro X
    exact onward H T I.symm K J R (by linear_combination -D) (by linear_combination E-D)
      X (by linear_combination W)
  intro X
  exact onward H T J.symm K.symm I R (by linear_combination -E) (by linear_combination D-E)
    X (by linear_combination W)

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
