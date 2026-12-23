import TorusFiveArborRefractStart
namespace Torus.Pencil.Arbor.Depth.Refract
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
open Torus.Pencil.Arbor.Depth.Chord Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Rift
variable {a₀:ℕ}

theorem relay (H:View a d z) (T:Tint 3 (a+2) d z f)
    (G:∀u:F,Gain (a+2) (d+1) z f u) (E:∀i:F,Quorum.Model a (f ∘ put i) (L i)):
    Quorum.Rules (3^a) L:=by
  refine ⟨fun i=>(E i).scale,?_,?_⟩
  · intro i l h u v w I J K O Y Z P
    obtain ⟨x,X⟩:=((E i).win u).point P
    exact diagonal H T G I J K O Y Z X ((E l).win v) ((E h).seen w) (.inl rfl)
  intro i l h u v w I J K O Y Z P
  obtain ⟨x,X⟩:=((E h).seen w).point P
  exact diagonal H T G J.symm K.symm I Y.symm Z.symm O X ((E i).win u) ((E l).win v) (.inr rfl)


theorem plain (H:Feasible 3 (k+a+1) n z) (T:Tint 3 (k+a+1) a z f)
    (G:∀u:F,Gain (k+a+1) (a+1) z f u) (S:¬ConstantClass (a+1) a f):
    ∃D:Quorum.Poll,Quorum.Model a f D:=by
  induction a generalizing n z f with
  | zero=>exact bottom H T S
  | succ a ih=>
    have H₁:=H.raise_height (Nat.le_succ n)
    have E (i:F):∃D:Quorum.Poll,Quorum.Model a (f ∘ put i) D:=
      ih (H₁.restrict i) (T.down H.lip i)
        (fun u=>lower_gain ((G u).down i) (by omega)) (fun Q=>S Q.up)
    choose L P using E
    have J:a+2≤k+a+2:=by omega
    exact ⟨_,Quorum.Model.join P (relay (view J le_rfl H T G)
      (trim_tint T J) (fun u=>shorten (G u) J) P)⟩

theorem large_color (H:Feasible 3 (k+a+1) n z) (T:Tint 3 (k+a+1) a z f)
    (G:∀u:F,Gain (k+a+1) (a+1) z f u) (S:¬ConstantClass (a+1) a f):
    ∃u:F,4*3^(k+a)≤3*groupSize 3 (k+a+1) f u:=by
  obtain ⟨D,P⟩:=plain H T G S
  obtain ⟨u,Q⟩:=P.scale.large
  refine ⟨u,?_⟩
  rw [scale H.lip T,P.count,pow_add,mul_left_comm 4,mul_left_comm 3]
  exact Nat.mul_le_mul_left _ Q

end Torus.Pencil.Arbor.Depth.Refract
