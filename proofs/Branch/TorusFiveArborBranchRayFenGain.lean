import TorusFiveArborBranchRayFenCurtain
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth


theorem Curtain.leaf (G:Curtain 0 n D z f) (W:Fit 0 D z f A):Gain 2 D z f A:=by
  have P (i:F) (v:ℕ) (V:v<3^1):(3:ℤ)^D∣child z i v-child z i 0:=by
    have X:i.val<3^1:=by simpa using i.val_lt
    have E:=G.grid.flat G.room X v V
    rw [show i.val+3^(0+1)*v=put i v by simp [put],
      show i.val=put i 0 by simp [put],dy G.grid.good.lip,show 0+1+D=D+1 by omega,pow_succ'] at E
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp E
  have H (i:F) (x:ℕ) (X:x<3^1):(3:ℤ)^D∣z (put i x)-z i.val:=by
    rw [show i.val=put i 0 by simp [put],dy G.grid.good.lip]
    exact dvd_mul_of_dvd_right (P i x X) _
  have K (i:F) (x:ℕ) (X:x<3^1):f i.val=f (put i x):=by
    have Q:=G.grid.same (put_lt i X)
    rw [show put i x%3^(0+1)=i.val by simpa [put] using Nat.mod_eq_of_lt i.val_lt] at Q
    exact Q
  refine ⟨?_,?_⟩
  · intro x X C y Y E
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    obtain ⟨l,v,V,rfl⟩:=breakdown Y
    have R:=W i.val (by simpa using i.val_lt) ((K i u U).trans C)
      l.val (by simpa using l.val_lt) ((K l v V).trans E) (by simp)
    rw [zero_add] at R
    convert dvd_add (dvd_sub (H l v V) (H i u U)) R using 1
    ring
  intro i
  refine ⟨?_,fun _=>trivial⟩
  intro x X _ y Y _
  simpa only [sub_sub_sub_cancel_right,Nat.cast_ofNat] using dvd_sub (P i y Y) (P i x X)

theorem Curtain.gain (G:Curtain a n D z f) (J:a<D)
    (Q:groupSize 3 (a+1) f A=2*3^a) (W:Fit a D z f A):
    Gain (1+a+1) D z f A:=by
  induction a generalizing n z f with
  | zero=>exact G.leaf W
  | succ a ih=>
    have h₁:=G.grid.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have M (i:F):Gain (1+a+1) D (child z i) (f ∘ put i) A:=
      ih (G.down i) (by omega) (G.grid.tips.level Q i) (subfit G.grid.good.lip W i)
    refine ⟨G.dense ?_ (fun i=>(M i).share) J,M⟩
    intro i
    have V:groupSize 3 (a+1) (f ∘ put i) A=2*3^a:=G.grid.tips.level Q i
    change 3^(1+a+1)<2*groupSize 3 (1+a+1) (f ∘ put i) A
    rw [(G.grid.down i).full,V,pow_succ',pow_add]
    norm_num
    have :=Nat.pow_pos (by decide:0<3) (n:=a)
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
