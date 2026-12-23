import TorusFiveArborStreamPrice
namespace Torus.Pencil.Arbor.Depth.Stream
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
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}

theorem full_or_two (H:Feasible 3 (a+1) n z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+1) z):
    (∀s:F,s≠0→∃x<3^(a+1),load (a+1) 1 s z x=3^a) ∨
    (PeaksAt a z ∧ PairedOrEmpty a z):=by
  by_cases K:∃r:F,r≠0 ∧ Loose a z r
  · obtain ⟨r,R,W⟩:=K
    obtain ⟨T,U⟩:=sparse H P₁ R W
    exact .inr ⟨U Q,T⟩
  left
  intro s N
  by_contra! L
  exact K ⟨s,N,fun x X=>(load_any (d:=1) H.free X N).lt_of_ne (L x X)⟩

theorem floor (H:Feasible 3 (a+1) n z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+1) z) (R:r≠0):
    ∃x<3^(a+1),2*3^a≤3*load (a+1) 1 r z x:=by
  rcases full_or_two H P₁ Q with K|⟨U,_⟩
  · obtain ⟨x,X,V⟩:=K _ R
    exact ⟨x,X,by omega⟩
  obtain ⟨x,X,V⟩:=U _ R
  exact ⟨x,X,V.ge⟩

theorem Data.solid (D:Data z α β) (H:Feasible 3 (a+2) n z) (P₁:¬Active (root 3 z))
    (Q:¬Quiet 3 (a+1) (child z i)) (I:α i=β i) (R:r≠0):
    beam (chart α β) i (α i) r≤1:=by
  have E:=(D.equal i).mp I
  have F₁:¬Active (root 3 (child z i)):=by
    rintro ⟨j,l,N⟩
    exact N ((E j).trans (E l).symm)
  obtain ⟨x,X,L⟩:=floor ((H.raise_height (Nat.le_succ n)).restrict i) F₁ Q R
  have V:=load_any (d:=1) H.free (put_lt i X) R
  have Z:cross (a+1) 1 r z i x=beam (chart α β) i (α i) r*3^a:=by
    rw [←put_self 3 x,scale_cross H.lip P₁,D.charge H.lip P₁,E]
  rw [load_step H.lip,Z,pow_succ'] at V
  exact Nat.le_of_mul_le_mul_right (by rw [one_mul];omega) (by positivity:0<3^a)

end Torus.Pencil.Arbor.Depth.Stream
