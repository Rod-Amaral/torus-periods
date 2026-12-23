import TorusFiveArborBraidCorner
namespace Torus.Pencil.Arbor.Depth.Braid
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

structure Two (a:ℕ) (f:ℕ→F) (w:F):Prop where
  absent:groupSize 3 (a+1) f w=0
  many:∀u:F,u≠w→3^a<groupSize 3 (a+1) f u
  mixed:∀u:F,u≠w→Split 0 u a f

theorem Two.ne (D:Two a f w) (X:x<3^(a+1)):f x≠w:=by
  intro K
  exact (Wave.present_iff.mp (show Present 3 (a+1) f w from ⟨x,X,K⟩)).ne' D.absent

theorem Two.binary (D:Two a f w) (Q:u≠v) (V:u≠w) (U:v≠w):
    Binary (a+1) f u v:=by
  intro x X
  have K:∀u v w h:F,u≠v→u≠w→v≠w→h≠w→h=u ∨ h=v:=by decide
  exact K _ _ _ _ Q V U (D.ne X)

theorem Two.sticks (D:Two a f w) (Q:u≠w):
    groupSize 3 (a+1) f u<2*3^a:=by
  obtain ⟨v,V,U⟩:=Trio.other Q
  have R:v≠u:=by assumption
  have K:v≠w:=by assumption
  have H:=(D.binary R.symm Q K).total R.symm
  have:=D.many v K
  rw [pow_succ'] at H
  omega

theorem Two.combine (G:∀i:F,Two a (f ∘ put i) w):Two (a+1) f w:=by
  constructor
  · rw [sizes]
    exact sum_eq_zero (fun i _=>(G i).absent)
  · intro u U
    rw [row_sum (i:=0) _ f u (by decide:(0:F)≠1),pow_succ']
    have:=(G 0).many u U
    have:=(G (0+1)).many u U
    have:=(G (0-1)).many u U
    omega
  exact fun u U i=>(G i).mixed u U

theorem build (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (G:∀i:F,Two a (f ∘ put i) (δ i)):
    Frame (Wave.matrix (a+1) f) δ (3^(a+1)):=by
  refine ⟨Nat.odd_iff.mp ((by decide:Odd 3).pow),fun i=>balance _ _,fun i=>(G i).absent,
    fun i u U=>lt_trans (by positivity:0<3^a) ((G i).many u U),?_⟩
  intro i u r O R
  obtain ⟨x,X,C⟩:=Wave.present_iff.mpr (show 0<groupSize 3 (a+1) (f ∘ put i) u from O)
  have D:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip,crossing_at T X C] at D
  exact (Nat.le_add_right _ _).trans D

end Torus.Pencil.Arbor.Depth.Braid
