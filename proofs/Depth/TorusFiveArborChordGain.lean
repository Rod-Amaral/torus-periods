import TorusFiveArborQuorumBase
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

def Near (a d q:ℕ) (z:ℕ→ℤ) (x y:ℕ):Prop :=
  Tree.fits 3 a d q ((y:ℤ)-x) (z y-z x)

theorem Near.flip (H:Near a d q z x y):Near a d q z y x:=by
  unfold Near Tree.fits at H ⊢
  simpa only [neg_sub,←mul_neg] using Int.ModEq.neg H

theorem Near.follow (H:Near a d q z x y) (K:Near a d q z y t):
    Near a d q z x t:=by
  unfold Near Tree.fits at H K ⊢
  simpa only [←mul_add,sub_add_sub_cancel] using Int.ModEq.add K H

theorem Near.trim (H:Near a d q z x y) (J:j≤a):Near j d q z x y:=
  BranchRay.trim H J

theorem gain_level (L:Lip 3 z) (G:Gain a d z f u)
    (X:x<3^a) (Y:y<3^a) (P:f x=u) (Q:f y=u)
    (J:j<a) (E:(3:ℤ)^j∣(y:ℤ)-x):(3:ℤ)^(j+d)∣z y-z x:=by
  induction j generalizing a z f x y with
  | zero=>
    cases a with
    | zero=>omega
    | succ a=>rw [zero_add];exact G.share _ X P _ Y Q
  | succ j ih=>
    cases a with
    | zero=>omega
    | succ a=>
      obtain ⟨i,x,X₁,rfl⟩:=breakdown X
      obtain ⟨l,y,Y₁,rfl⟩:=breakdown Y
      obtain rfl:=same_put E
      rw [dy L,show j+1+d=j+d+1 by omega,pow_succ']
      exact mul_dvd_mul_left _ (ih (Lip.sub L _) (G.down _) X₁ Y₁ P Q (by omega) (one_less E))

theorem lower_gain (G:Gain a d z f u) (R:j≤d):Gain a j z f u:=by
  induction a generalizing z f with
  | zero=>trivial
  | succ a ih=>
    exact ⟨fun _ X P _ Y Q=>(pow_dvd_pow _ R).trans (G.share _ X P _ Y Q),
      fun i=>ih (G.down i)⟩

theorem Near.tied (H:Near a d q z x y) (L:Lip 3 z) (G:Gain b (d+1) z f u)
    (X:x<3^b) (Y:y<3^b) (P:f x=u) (Q:f y=u)
    (R:(q:F)≠0) (J:a≤b):(3:ℤ)^a∣(y:ℤ)-x:=by
  induction a with
  | zero=>simp
  | succ a ih=>
    have Z:=gain_level L G X Y P Q (show a<b by omega) (ih (H.trim (by omega)) (by omega))
    rw [show a+(d+1)=a+1+d by omega] at Z
    have V:=dvd_add (Int.modEq_iff_dvd.mp H) Z
    rw [sub_add_cancel,mul_assoc,add_comm (a+1) d,pow_add] at V
    have U:¬(3:ℤ)∣(q:ℤ):=by
      intro K
      apply R
      have W:=ZMod.intCast_zmod_eq_zero_iff_dvd (q:ℤ) 3
      simpa using W.mpr K
    have A:=Nat.prime_iff_prime_int.mp (by decide:Nat.Prime 3)
    exact A.pow_dvd_of_dvd_mul_left (a+1) U
      ((mul_dvd_mul_iff_left (pow_ne_zero _ A.ne_zero)).mp V)

end Torus.Pencil.Arbor.Depth.Chord
