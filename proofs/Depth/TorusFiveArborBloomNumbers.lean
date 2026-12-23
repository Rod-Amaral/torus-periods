import TorusFiveArborChordCost
namespace Torus.Pencil.Arbor.Depth.Bloom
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
open Torus.Pencil.Arbor.Depth.Chord

noncomputable def solidCount:ℕ→(ℕ→F)→F→ℕ
  | 0,f,u=>if Solid 3 1 f u then 1 else 0
  | a+1,f,u=>∑i:F,solidCount a (f ∘ put i) u

structure Numbers (N:ℕ) (D:Quorum.Poll) (B:F→ℕ):Prop where
  mass:∑u:F,D.win u=N
  total:(∑u:F,D.seen u)+(∑u:F,B u)=2*N
  small:∀u:F,D.win u≤D.seen u
  room:∀u:F,D.seen u≤N
  full:∀u:F,B u≤D.win u
  few:∀u v w:F,u≠v→u≠w→v≠w→0<D.win u→0<D.win v→D.win w=0→3*D.seen w≤N

structure Stats (a:ℕ) (f:ℕ→F) (D:Quorum.Poll):Prop where
  stat:Numbers (3^a) D (solidCount a f)
  win:∀u:F,Quorum.Pack a f u 1 (D.win u)
  seen:∀u:F,Quorum.Pack a f u 0 (D.seen u)
  count:∀u:F,groupSize 3 (a+1) f u=D.win u+D.seen u+solidCount a f u

theorem positive (P:0<solidCount a f u):
    ∃x y t:ℕ,Mark a f u 0 x ∧ Mark a f u 0 y ∧ Mark a f u 0 t ∧
      x≠y ∧ x≠t ∧ y≠t ∧ (3:ℤ)^a∣(y:ℤ)-x ∧ (3:ℤ)^a∣(t:ℤ)-x:=by
  induction a generalizing f with
  | zero=>
    rw [solidCount] at P
    split at P
    · rename_i S
      refine ⟨0,1,2,⟨by decide,S _ (by decide),by simp⟩,⟨by decide,S _ (by decide),by simp⟩,
        ⟨by decide,S _ (by decide),by simp⟩,by decide,by decide,by decide,by simp,by simp⟩
    omega
  | succ a ih=>
    rw [solidCount] at P
    obtain ⟨i,H⟩:∃i:F,0<solidCount a (f ∘ put i) u:=by
      by_contra! L
      exact P.ne' (sum_eq_zero (fun i _=>Nat.eq_zero_of_le_zero (L i)))
    obtain ⟨x,y,t,X,Y,T,I,J,K,R,S⟩:=ih H
    refine ⟨_,_,_,X.lift,Y.lift,T.lift,(put_injective i).ne I,(put_injective i).ne J,
      (put_injective i).ne K,?_,?_⟩
    · rw [dx,pow_succ'];exact mul_dvd_mul_left _ R
    rw [dx,pow_succ'];exact mul_dvd_mul_left _ S

end Torus.Pencil.Arbor.Depth.Bloom
