import TorusFiveArborBraidOne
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

theorem blank_leaf (L:Lip 3 z) (T:Tint 3 1 0 z f) (J:0<d)
    (G:PartialPrefix 3 1 (d+1) z f u) (X:x<3^1) (C₀:f x=u) (R:r≠0):
    load 1 d r z x=0:=by
  obtain ⟨i,x,Y,rfl⟩:=breakdown X
  rw [load_step L,no_out T G J Y C₀ R]
  simp [load,wt]

theorem under (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 1 z f)
    (Q:¬Quiet 3 2 z) (X:x<3^1) (C₀:f (put i x)=u)
    (R:r≠0) (E:beam (Wave.matrix 1 f) i u r=1):
    1≤gap 2 1 r z (put i x):=by
  have P₁:=starts T
  have K:=load_any (d:=1) H.free (put_lt i X) R
  rw [load_step H.lip,crossing_at T X C₀,E] at K
  obtain ⟨y,Y,V⟩:=Stream.floor H P₁.flat Q R
  have Z:=le_gap Y (P₁ _ (put_lt i X) y Y) r
  rw [load_step H.lip,crossing_at T X C₀,E] at Z
  norm_num only at K V Z
  omega

theorem bottom (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 1 z f)
    (V:Binary 2 f u v) (N:u≠v) (S:Split 0 u 1 f) (M:5≤groupSize 3 2 f u)
    (G:Trail.Path 0 (d+1) 2 z f u) (J:1<d):
    ∃x<3^2,f x=u ∧ Break 1 d z x:=by
  obtain ⟨i,I,_,Y⟩:=G.2
  have W:=S.down i
  rw [Split] at W
  norm_num at W I
  have U:groupSize 3 1 (f ∘ put i) u=2:=by omega
  obtain ⟨x,X,C₀⟩:=Wave.present_iff.mpr (by omega:0<groupSize 3 1 (f ∘ put i) u)
  obtain ⟨Q,s,P,R⟩:=lone H T U X C₀
  obtain ⟨r,F₁,E⟩:=one_ray V N S M U
  have B:=under H T Q X C₀ F₁ E
  refine ⟨_,put_lt i X,C₀,?_,s,r,P,F₁,by norm_num only;omega⟩
  intro l L
  rw [load_step H.lip,no_out T G.share J X C₀ L,
    blank_leaf (Lip.sub H.lip i) (T.down H.lip i) (by omega:0<d) Y.share X C₀ L]

end Torus.Pencil.Arbor.Depth.Braid
