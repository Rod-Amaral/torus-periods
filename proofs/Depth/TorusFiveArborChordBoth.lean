import TorusFiveArborChordDigitCode
namespace Torus.Pencil.Arbor.Depth.Chord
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
open Torus.Pencil.Arbor.Depth.Quorum
variable {L:F→Quorum.Poll} {D:Quorum.Poll} {c g₁ g₂:ℕ} {U V:Finset ℕ} {o₁ o₂:ℕ}

theorem compare_rows (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (G:∀u:F,Gain (a+2) (d+1) z f u)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:u≠v) (Y:u≠w) (Z:v≠w)
    (X:Mark a (f ∘ put i) u s x)
    (B:Quorum.Pack a (f ∘ put l) v 1 N) (C:Quorum.Pack a (f ∘ put h) w j A)
    (L:s=1 ∨ j=1):N+A≤3^a:=by
  obtain ⟨r,R,E,F₁⟩:=Lens.different3 i l h u v w I.symm J.symm K O Y.symm Z.symm
  obtain ⟨U,U₁,U₂,U₃⟩:=project H T (G v) I R E X B
  obtain ⟨V,V₁,V₂,V₃⟩:=project H T (G w) J R F₁ X C
  have P:Disjoint U V:=by
    apply disjoint_left.mpr
    intro q M W
    obtain ⟨y,Q,B₁⟩:=U₃ q M
    obtain ⟨t,P,C₁⟩:=V₃ q W
    have D:(q:F)≠0:=((mem_filter.mp (U₁ M)).2.trans_ne R)
    rcases L with rfl|rfl
    · exact crowd H G I J K D X Q P.1 C₁.flip (C₁.flip.follow B₁)
    exact crowd H G K I.symm J.symm D Q P X.1 B₁ C₁
  rw [←U₂,←V₂,←card_union_of_disjoint P,←rays_card a r]
  exact card_le_card (union_subset U₁ V₁)

theorem rules (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (G:∀u:F,Gain (a+2) (d+1) z f u) (E:∀i:F,Quorum.Model a (f ∘ put i) (L i)):
    Quorum.Rules (3^a) L:=by
  refine ⟨fun i=>(E i).scale,?_,?_⟩
  · intro i l h u v w I J K O Y Z P
    obtain ⟨x,X⟩:=((E i).win u).point P
    exact compare_rows H T G I J K O Y Z X ((E l).win v) ((E h).seen w) (.inl rfl)
  intro i l h u v w I J K O Y Z P
  obtain ⟨x,X⟩:=((E h).seen w).point P
  exact compare_rows H T G J.symm K.symm I Y.symm Z.symm O X ((E i).win u) ((E l).win v) (.inr rfl)

end Torus.Pencil.Arbor.Depth.Chord
