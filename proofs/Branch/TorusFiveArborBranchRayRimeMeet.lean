import TorusFiveArborBranchRayRimeLift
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

theorem unite (W:Screened m d z f A r) (R:r≠0)
    (H:Feasible 3 (m+1) n z) (P:PartialPrefix 3 (m+1) d z f A)
    (φ:F→F)
    (U:∀i:F,0<stripe m f (tint 3 d z) A i (φ i))
    (V:∀i l:F,i≠l → 3^m<stripe m f (tint 3 d z) A i (φ i)+stripe m f (tint 3 d z) A l (φ l)):
    ∀i l:F,φ i=φ l:=by
  have K (i l:F) (I:i≠l):φ l-φ i≠r*(l-i):=by
    intro E
    have :=W.add I E
    exact (V i l I).not_ge this
  have D (i l:F):φ i=φ l:=by
    by_contra E
    have I:i≠l:=fun U=>E (congrArg φ U)
    obtain ⟨h,J,L⟩:=Torus.Pencil.Trio.other I
    have F₁:φ l-φ i=(-r)*(l-i) ∧ φ h-φ i=(-r)*(h-i):=by
      exact (show ∀i l h r x y z:F,i≠l → i≠h → l≠h → r≠0 → x≠y →
        y-x≠r*(l-i) → z-x≠r*(h-i) → z-y≠r*(h-l) →
        y-x=(-r)*(l-i) ∧ z-x=(-r)*(h-i) by decide +kernel)
        i l h r _ _ _ I L.symm J.symm R E (K i l I) (K i h L.symm) (K l h J.symm)
    obtain ⟨x,X,C,Y⟩:=stripe_point (U i)
    have U:=(stripe_cost P X C Y (-r)).trans (load_any H.free (put_lt i X) (neg_ne_zero.mpr R))
    rw [rays_ext _ I L.symm J.symm,←F₁.1,←F₁.2,add_sub_cancel,add_sub_cancel] at U
    exact (V l h J.symm).not_ge U
  exact D

theorem common (G:Deviant z f A n):
    ∃i l h B:F,i≠l ∧ i≠h ∧ l≠h ∧ 4≤stripe 2 f (tint 3 3 z) A i B ∧
    stripe 2 f (tint 3 3 z) A l B=6 ∧ stripe 2 f (tint 3 3 z) A h B=6:=by
  obtain ⟨i,W⟩:=G.missing
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=by
    exact ⟨i+1,i-1,by simp,Ne.symm (by simp),(show ∀i:F,i+1≠i-1 by decide) _⟩
  let B:=A+1
  let C:=A-1
  have O:A≠B:=by simp [B]
  have Y:A≠C:=Ne.symm (by simp [C])
  have Z:B≠C:=(show ∀A:F,A+1≠A-1 by decide) _
  have P:(∃U:F,4≤stripe 2 f (tint 3 3 z) A i U) ∧
      (∃U:F,stripe 2 f (tint 3 3 z) A l U=6) ∧
      (∃U:F,stripe 2 f (tint 3 3 z) A h U=6):=by
    rcases G.openTips.extremes G.good G.color G.full I J K O Y Z W with E|E
    · exact G.cross I J K O Y Z E
    have :=G.cross J I K.symm O Y Z E
    exact ⟨this.1,this.2.2,this.2.1⟩
  obtain ⟨⟨U,P⟩,⟨D,E⟩,⟨F₁,L⟩⟩:=P
  let φ:F→F:=fun j=>if j=i then U else if j=l then D else F₁
  let m:=fun j:F=>stripe 2 f (tint 3 3 z) A j (φ j)
  have C₁:4≤m i:=by simpa [m,φ] using P
  have C₂:m l=6:=by simpa [m,φ,I.symm] using E
  have C₃:m h=6:=by simpa [m,φ,J.symm,K.symm] using L
  have C₄ (j:F):4≤m j ∧ (j≠i→m j=6):=by
    rcases (show ∀i l h j:F,i≠l → i≠h → l≠h → j=i ∨ j=l ∨ j=h by decide) i l h j I J K
      with rfl|rfl|rfl <;>simp_all only [ne_eq,not_true_eq_false,IsEmpty.forall_iff,
        and_true,implies_true] <;>omega
  obtain ⟨r,R,V⟩:=G.shade
  have S:=unite V R G.good (agree_digit G.color A) φ
    (fun j=>lt_of_lt_of_le (by decide:0<4) (C₄ j).1) (by
      intro j k K₁
      change 3^2<m j+m k
      have :=C₄ j;have :=C₄ k
      by_cases W₁:j=i
      · have :=(C₄ k).2 (by exact K₁.symm ∘ fun E=>E.trans W₁.symm)
        omega
      have :=(C₄ j).2 W₁
      omega)
  refine ⟨i,l,h,φ i,I,J,K,C₁,?_,?_⟩
  · rw [S i l];exact C₂
  rw [S i h];exact C₃

theorem common_chunk (G:Deviant z f A n):Chunk 3 4 16 z f A:=by
  obtain ⟨i,l,h,B,I,J,K,U,V,W⟩:=common G
  apply chunk (B:=B) (agree_digit G.color A)
  rw [←ordered (fun j=>stripe 2 f (tint 3 3 z) A j B) I J K]
  omega

theorem as_bin (m:ℕ) (f g:ℕ→F) (A i B:F):
    stripe m f g A i B=Orchard.bins m f g A i B:=by
  unfold stripe Fern.band Zebra.pocket Orchard.bins
  rw [filter_image,card_image_of_injective _ (put_injective i),filter_filter]

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
