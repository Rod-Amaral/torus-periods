import TorusFiveArborFlareAmount
namespace Torus.Pencil.Arbor.Depth.Flare
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Braid Torus.Pencil.Arbor.Depth.Trine
variable {c:ℕ}

structure Pair (k t:ℕ) (f:ℕ→F) (w:F):Prop where
  absent:groupSize 3 (k+t+1) f w=0
  mixed:∀u:F,u≠w→Split k u t f

theorem absent_binary (G:groupSize 3 a f w=0) (N:u≠v) (V:u≠w) (U:v≠w):
    Binary a f u v:=by
  intro x X
  have K:∀u v w h:F,u≠v→u≠w→v≠w→h≠w→h=u ∨ h=v:=by decide
  apply K _ _ _ _ N V U
  intro L
  exact (Wave.present_iff.mp (show Present 3 a f w from ⟨x,X,L⟩)).ne' G

theorem pair (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f)
    (J:groupSize 3 (k+t+1) f w=0) (Q:¬ConstantClass (k+t+1) t f):
    Pair k t f w:=by
  refine ⟨J,fun u U=>?_⟩
  obtain ⟨v,V,Y⟩:=Trio.other U
  exact full_split L T (absent_binary J Y.symm U V) Y.symm Q

theorem board (H:Feasible 3 (k+t+2) n z) (T:Tint 3 (k+t+2) d z f)
    (G:∀i:F,Pair k t (f ∘ put i) (δ i)):
    Braid.Frame (Wave.matrix (k+t+1) f) δ (3^(k+t+1)):=by
  refine ⟨Nat.odd_iff.mp ((by decide:Odd 3).pow),fun i=>balance _ _,fun i=>(G i).absent,
    fun i u U=>lt_of_lt_of_le (by positivity:0<3^(k+t)) ((G i).mixed _ U).count.1,?_⟩
  intro i u r O R
  obtain ⟨x,X,C⟩:=Wave.present_iff.mpr (show 0<groupSize 3 (k+t+1) (f ∘ put i) u from O)
  have D:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip,crossing_at T X C] at D
  exact (Nat.le_add_right _ _).trans D

end Torus.Pencil.Arbor.Depth.Flare
