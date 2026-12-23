import TorusFiveArborBranchRayRimePair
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

theorem pin (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (Q:PartialPrefix 3 m d (child z i) (f ∘ put i) A) (X:x<3^m) (C:f (put i x)=A):
    Fixed m d z f A i (tint 3 d z (put i x)):=by
  intro y Y T
  apply Pure.z_tint (P _ (put_lt i X) C _ (put_lt i Y) T)
  rw [dy H,pow_succ']
  exact mul_dvd_mul_left _ (Q _ X C _ Y T)

theorem twenty (H:Lip 3 z) (Q:OpenTips 2 f) (V:groupSize 3 3 f A=18)
    (P:PartialPrefix 3 3 d z f A)
    (G:Gain 2 d (child z i) (f ∘ put i) A)
    (L:∀w<3^3,f w=A→need 3 (b+1) d z w≤33)
    (X:x<3^2) (C:f (put i x)=A) (R:r≠0):
    let w:=Flow.toll 3 3 z (put i x) d r
    (w=0 ∨ 6≤w) ∧ (Screened 2 d z f A r → w≠6):=by
  have U:matrix f 2 i A=6:=Q.level V i
  have D:∀y<3^2,(f ∘ put i) y=A→need 2 (b+1) d (child z i) y≤7:=by
    intro y Y E
    have :=Groups.price_step H P (i:=i) Y E (b+1)
    have :=L _ (put_lt i Y) E
    unfold matrix at U
    norm_num only [Nat.reduceAdd] at *
    omega
  have K:=six_toll (Lip.sub H i) (Q.down i) U G D X C R
  have B:=six_fee (Lip.sub H i) (Q.down i) U G (b+1) X C
  have F₁:=pin H P G.share X C
  have E:=price_eq H P X C rfl (b:=b) (by
    have :=L _ (put_lt i X) C
    rw [U,V];norm_num only [Nat.reduceAdd];omega) R
  simp only [Nat.reduceAdd] at E
  let c:=tint 3 d z (put i x)
  let t:=rays (Orchard.bins 2 f (tint 3 d z) A) i c r
  have M:0<t→6≤Flow.toll 3 3 z (put i x) d r:=by
    intro Z
    rw [←U]
    exact mirror_pos H P F₁ X C Z
  dsimp only
  constructor
  · unfold t c at M
    omega
  intro W
  have W₁:=screen_three W i c
  dsimp only [c] at W₁
  rw [F₁.sum,U] at W₁
  norm_num only [Nat.reducePow] at W₁
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
