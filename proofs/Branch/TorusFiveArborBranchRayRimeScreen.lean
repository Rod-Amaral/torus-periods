import TorusFiveArborBranchRayRimeExcess
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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

theorem screen_three (W:Screened m d z f A r) (i B:F):
    let M:=Orchard.bins m f (tint 3 d z) A
    M i B + rays M i B r≤3^m:=by
  let g:ℕ→F:=fun x=>if f x=A ∧ tint 3 d z x=B+r*((x:F)-i) then 0 else 1
  have E (x:ℕ):g x=0 ↔ f x=A ∧ tint 3 d z x=B+r*((x:F)-i):=by simp [g]
  have C:groupSize 3 (m+1) g 0≤3^m:=by
    apply W
    · intro u U
      obtain ⟨X,V⟩:=mem_filter.mp U
      exact ⟨mem_range.mp X,((E _).mp V).1⟩
    intro u U v V
    rw [((E u).mp (mem_filter.mp U).2).2,((E v).mp (mem_filter.mp V).2).2]
    ring
  have D (h:F):groupSize 3 m (g ∘ put h) 0=
      Orchard.bins m f (tint 3 d z) A h (B+r*(h-i)):=by
    unfold groupSize Orchard.bins
    congr 1
    ext x
    have H:(put h x:F)=h:=by simp [put,show (3:F)=0 by decide]
    simp only [mem_filter,Function.comp_apply,E,H]
  rw [Duet.sizes,Braid.row _ (by simp:i≠i+1) ((show ∀i:F,i≠i-1 by decide) i)
    ((show ∀i:F,i+1≠i-1 by decide) i),D,D,D,add_assoc] at C
  simp only [sub_self,mul_zero,add_zero,add_sub_cancel_left,sub_right_comm i 1 i,
    zero_sub,mul_neg,mul_one,←sub_eq_add_neg] at C
  exact C

theorem mirror (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A) (G:Fixed m d z f A i B)
    (X:x<3^m) (C:f (put i x)=A) (I:h≠i)
    (L:0<Orchard.bins m f (tint 3 d z) A h (B+r*(h-i))):
    matrix f m i A≤Flow.toll 3 (m+1) z (put i x) d r:=by
  obtain ⟨y,Y⟩:=card_pos.mp L
  obtain ⟨U,E,Q⟩:=mem_filter.mp Y
  have K:=G.hit H P I (mem_range.mp U) E Q (r:=r) (by ring)
  exact K.trans (toll_ge (put_lt h (mem_range.mp U))
    (P _ (put_lt i X) C _ (put_lt h (mem_range.mp U)) E) r)

theorem mirror_pos (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A) (G:Fixed m d z f A i B)
    (X:x<3^m) (C:f (put i x)=A)
    (L:0<rays (Orchard.bins m f (tint 3 d z) A) i B r):
    matrix f m i A≤Flow.toll 3 (m+1) z (put i x) d r:=by
  have I:i≠i+1:=by simp
  have J:i≠i-1:=(show ∀i:F,i≠i-1 by decide) i
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) i
  rw [rays_ext _ I J K] at L
  rcases Nat.add_pos_iff_pos_or_pos.mp L with L|L
  · exact mirror H P G X C I.symm L
  · exact mirror H P G X C J.symm L

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
