import TorusFiveArborBranchRayRimeConclusion
import TorusFiveArborCaravanConclusion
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

theorem capacity (H:Feasible 3 (m+2) n z) (X:x<3^(m+2)) (R:(q:F)≠0)
    (K:∀y∈U,y<3^(m+2) ∧ Exact 3 0 ((y:ℤ)-x) ∧ Chord.Near 2 d q z x y):
    U.card≤3^m:=by
  have B (y:ℕ) (Y:y∈U):∃b:ℕ,b<3^(m+2) ∧ (b:F)=q ∧ partner 3 (m+2) d b z x y ∧
      (3:ℤ)^2∣(b:ℤ)-q:=by
    obtain ⟨_,E,T⟩:=K y Y
    obtain ⟨b,M,V,A₁⟩:=Sector.extend E (BranchRay.one_digit rfl (T.trim (by omega:1≤2)))
      (by omega:0<m+2)
    exact ⟨b,M,V,⟨by rintro rfl;exact E.2 (by simp),A₁⟩,Sector.precise E T
      (BranchRay.trim A₁ (by omega))⟩
  choose! g P using B
  have A:3^m= ((range (3^(m+2))).filter (fun j:ℕ=>(↑(3:ℕ):ℤ)^2∣(j:ℤ)-q)).card:=by
    rw [Tree.residue_size (p:=3) (by omega:2≤m+2) q,show m+2-2=m by omega]
  rw [A]
  apply card_le_card_of_injOn g
  · intro y Y
    exact mem_filter.mpr ⟨mem_range.mpr (P y Y).1,(P y Y).2.2.2⟩
  intro y Y v V E
  have J:=Torus.Pencil.unique (d:=d) (t:=g y) H.free X (by rw [(P y Y).2.1];exact R)
  rw [←card_filter] at J
  apply card_le_one.mp J
  · exact mem_filter.mpr ⟨mem_range.mpr (K y Y).1,(P y Y).2.2.1⟩
  rw [E]
  exact mem_filter.mpr ⟨mem_range.mpr (K v V).1,(P v V).2.2.1⟩

def adjusted (d:ℕ) (r:F) (z:ℕ→ℤ) (x:ℕ):ℤ:=z x-(3:ℤ)^d*r.val*x

def lifted (d:ℕ) (r:F) (z:ℕ→ℤ):ℕ→F:=tint 3 (d+1) (adjusted d r z)

theorem coarse (T:Tint 3 m d z f)
    (X:x<3^m) (Y:y<3^m) (P:f y-f x=r*((y:F)-x)):
    (3:ℤ)^(d+1)∣adjusted d r z y-adjusted d r z x:=by
  have K:=Pure.line_match T X Y P
  rw [matchAt,Int.modEq_iff_dvd,show 0+1+d=d+1 by omega] at K
  rw [show adjusted d r z y-adjusted d r z x=
      -((3:ℤ)^d*r.val*((y:ℤ)-x)-(z y-z x)) by unfold adjusted;ring,dvd_neg]
  exact K

theorem fine (T:Tint 3 m d z f)
    (X:x<3^m) (Y:y<3^m) (P:f y-f x=r*((y:F)-x))
    (Q:lifted d r z y-lifted d r z x=α*((y:F)-x)):
    Chord.Near 2 d (r.val+3*α.val) z x y:=by
  have K:matchAt 3 (d+1) 0 α ((y:ℤ)-x) (adjusted d r z y-adjusted d r z x):=by
    apply tint_match (d:=d+1) (j:=0)
      (by rw [zero_add];exact coarse T X Y P) (by rw [pow_zero,one_mul])
    simpa [lifted] using Q
  rw [matchAt,Int.modEq_iff_dvd,show 0+1+(d+1)=2+d by omega] at K
  rw [Chord.Near,Tree.fits,Int.modEq_iff_dvd]
  rw [show (↑(3:ℕ):ℤ)^d*((↑(r.val+3*α.val:ℕ)):ℤ)*((y:ℤ)-x)-(z y-z x)=
      (3:ℤ)^(d+1)*α.val*((y:ℤ)-x)-(adjusted d r z y-adjusted d r z x)
      by unfold adjusted;push_cast;ring]
  exact K

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
