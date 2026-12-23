import TorusFiveArborStreamBounds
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

theorem Loose.sub (W:Loose (a+1) z r) (L:Lip 3 z) (i:F):Loose a (child z i) r:=by
  intro x X
  have K:=W _ (put_lt i X)
  rw [load_step L,pow_succ'] at K
  exact lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt K) (by decide)

theorem Data.mute (D:Data z α β) (L:Lip 3 z) (P₁:¬Active (root 3 z))
    (I:∀i:F,α i=α 0 ∧ α i=β i) (i:F):
    ¬Active (root 3 (child z i)) ∧ ∀r:F,r≠0→∀x:ℕ,cross (a+1) 1 r z i x=0:=by
  have V (l t:F):Trio.color z l t=α 0:=((D.equal l).mp (I l).2 t).trans (I l).1
  constructor
  · rintro ⟨j,l,N⟩
    exact N ((V i j).trans (V i l).symm)
  intro r R x
  have E (l u:F) (N:u≠α 0):chart α β l u=0:=by
    simp [chart,count,←(I l).2,(I l).1,N]
  rw [←put_self 3 x,scale_cross L P₁,D.charge L P₁,beam,V,E _ _ (by simpa using R),
    E _ _ (by simpa using R)]
  simp

theorem Data.sizes (D:Data z α β) (L:Lip 3 z) (P₁:¬Active (root 3 z))
    (S:divided α β) (R:r≠0) (i j:F):
    0<cross 1 1 r z i j.val ∧ cross 1 1 r z i j.val≤2:=by
  rw [D.charge L P₁]
  exact S.2.1 i _ ((D.occupied i _).mpr ⟨j,rfl⟩) r R

theorem Data.packet (D:Data z α β) (H:Feasible 3 (a+2) n z) (P₁:¬Active (root 3 z))
    (S:divided α β) (R:r≠0) (i j:F) (X:x<3^a):
    load (a+2) 1 r z (put i (put j x))=cross 1 1 r z i j.val*3^a:=by
  rw [load_step H.lip,scale_cross H.lip P₁]
  have V:load (a+1) 1 r (child z i) (put j x)=0:=by
    have K:cross 1 1 r z i j.val≠0:=(D.sizes H.lip P₁ S R i j).1.ne'
    cases a with
    | zero=>
      exact Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (forbid_level (H.raise_height (Nat.le_add_right n 2)) P₁ R K x X))
    | succ a=>exact no_internal (H.raise_height (Nat.le_add_right n 3)) P₁ R K (D.active S i) X
  rw [V,mul_zero,add_zero]

end Torus.Pencil.Arbor.Depth.Stream
