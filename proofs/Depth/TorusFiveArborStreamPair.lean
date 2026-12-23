import TorusFiveArborStreamPacket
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

def Paired (a:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∀r:F,r≠0→3^a≤3*load (a+1) 1 r z x ∧ 3*load (a+1) 1 r z x≤2*3^a

def PeaksAt (a:ℕ) (z:ℕ→ℤ):Prop :=
  ∀r:F,r≠0→∃x<3^(a+1),3*load (a+1) 1 r z x=2*3^a

theorem Data.paired (D:Data z α β) (H:Feasible 3 (a+2) n z) (P₁:¬Active (root 3 z))
    (S:divided α β) (X:x<3^(a+2)):Paired (a+1) z x:=by
  have Y:x/3<3^(a+1):=(Nat.div_lt_iff_lt_mul (by decide:0<3)).mpr (by rwa [←pow_succ])
  have Z:x/3/3<3^a:=(Nat.div_lt_iff_lt_mul (by decide:0<3)).mpr (by rwa [←pow_succ])
  intro r R
  have K:=D.sizes H.lip P₁ S R (x:F) ((x/3:ℕ):F)
  have U:=Nat.mul_le_mul_right (3^a) K.2
  have W:=Nat.mul_le_mul_right (3^a) (show 1≤_ from K.1)
  rw [one_mul] at W
  rw [←put_self 3 x,←put_self 3 (x/3),D.packet H P₁ S R _ _ Z,pow_succ']
  omega

theorem Data.peak (D:Data z α β) (H:Feasible 3 (a+2) n z) (P₁:¬Active (root 3 z))
    (S:divided α β):PeaksAt (a+1) z:=by
  intro r R
  obtain ⟨i,u,U,B⟩:=S.2.2 r R
  obtain ⟨j,_,J⟩:=D.crossing H.lip P₁ U r
  have X:0<3^a:=by positivity
  refine ⟨_,put_lt i (put_lt j X),?_⟩
  rw [D.packet H P₁ S R i j X,J,B,pow_succ',mul_left_comm]

end Torus.Pencil.Arbor.Depth.Stream
