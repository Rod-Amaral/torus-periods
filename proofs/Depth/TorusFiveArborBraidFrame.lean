import TorusFiveArborTrailRule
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

structure Frame (M:Map') (δ:F→F) (N:ℕ):Prop where
  odd:N%2=1
  mass:∀i:F,∑u:F,M i u=N
  zero:∀i:F,M i (δ i)=0
  pos:∀i u:F,u≠δ i→0<M i u
  room:∀i u r:F,0<M i u → r≠0 → beam M i u r≤N

theorem row (g:F→ℕ) (D:u≠v) (E:u≠w) (R:v≠w):
    ∑x:F,g x=g u+g v+g w:=by
  rw [Trio.three u v w D E R,sum_insert (by simp [D,E]),sum_insert (by simp [R]),sum_singleton,add_assoc]

theorem Frame.pair (G:Frame M δ N) (D:u≠v) (E:u≠δ i) (R:v≠δ i):
    M i u+M i v=N:=by
  have K:=G.mass i
  rwa [row _ D E R,G.zero,add_zero] at K

theorem arc (M:Map') (I:i≠l) (J:i≠h) (K:l≠h)
    (Q:u≠v) (V:u≠w) (U:v≠w):
    ∃r:F,r≠0 ∧ beam M i u r=M l v+M h w:=by
  have T:∀i l h u v w:F, i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
      ∃r:F,r≠0 ∧ ((i+1=l ∧ i-1=h ∧ u+r=v ∧ u-r=w) ∨
        (i+1=h ∧ i-1=l ∧ u+r=w ∧ u-r=v)):=by decide +kernel
  obtain ⟨r,R,D⟩:=T i l h u v w I J K Q V U
  refine ⟨r,R,?_⟩
  rcases D with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · rw [beam,a,b,c,d]
  rw [beam,a,b,c,d,add_comm]

theorem Frame.three (G:Frame M δ N) (I:i≠l) (J:i≠h) (K:l≠h)
    (Q:u≠v) (V:u≠w) (U:v≠w)
    (O:u≠δ i) (P:v≠δ l) (Z:w≠δ h):
    M i u+M l v≤N ∧ M i u+M h w≤N ∧ M l v+M h w≤N:=by
  have aux {a b c d e g:F} (X:a≠b) (Y:a≠c) (W:b≠c)
      (L:d≠e) (A:d≠g) (B:e≠g) (R:d≠δ a):M b e+M c g≤N:=by
    obtain ⟨r,T,H⟩:=arc M X Y W L A B
    exact H ▸ G.room a d r (G.pos _ _ R) T
  exact ⟨aux J.symm K.symm I V.symm U.symm Q Z,aux I.symm K J Q.symm U V P,
    aux I J K Q V U O⟩

end Torus.Pencil.Arbor.Depth.Braid
