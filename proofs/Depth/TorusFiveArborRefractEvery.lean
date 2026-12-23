import TorusFiveArborRefractExclusion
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

theorem block_pair (E:∀{y:ℕ→ℤ} {g:ℕ→F},Feasible 3 6 (6+(b+d+1)) y→
      Tint 3 6 s y g→(∀u:F,Gain 6 d y g u)→False) (H:Feasible 3 (a+6) (a+6+(b+d+1)) z)
    (T:Tint 3 (a+6) (a+s) z f) (W:t<3^a):
    ∃x:ℕ,x<3^(a+6) ∧ ∃y:ℕ,y<3^(a+6) ∧ ∃j:ℕ,a≤j ∧ j<a+6 ∧
      (3:ℤ)^a∣(x:ℤ)-t ∧ (3:ℤ)^j∣(y:ℤ)-x ∧ f x=f y ∧
      ¬(3:ℤ)^(d+j)∣z y-z x:=by
  induction a generalizing t z f with
  | zero=>
    by_contra! R
    rw [zero_add s] at T
    apply E H T
    intro u
    apply to_gain H.lip
    intro x X A y Y B j K E
    exact R x X y Y j (Nat.zero_le _) K (by simp) E (A.trans B.symm)
  | succ a ih=>
    rw [show a+1+s=a+s+1 by omega] at T
    obtain ⟨i,t,W₁,rfl⟩:=breakdown W
    rw [show a+1+6+(b+d+1)=a+6+(b+d+1)+1 by omega] at H
    obtain ⟨x,X,y,Y,j,U,V,B,E,F₁,K⟩:=ih (H.restrict i) (T.down H.lip i) W₁
    refine ⟨_,put_lt i X,_,put_lt i Y,j+1,by omega,by omega,?_,?_,F₁,?_⟩
    · rw [dx,pow_succ'];exact mul_dvd_mul_left _ B
    · rw [dx,pow_succ'];exact mul_dvd_mul_left _ E
    rw [dy H.lip,←add_assoc,pow_succ']
    exact fun L=>K ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp L)


theorem every4 (H:Feasible 3 (a+6) (2*(a+6)+2) z)
    (P:Prefix 3 (a+6) (a+4) z) (W:t<3^a):
    ∃x:ℕ,x<3^(a+6) ∧ ∃y:ℕ,y<3^(a+6) ∧ ∃j:ℕ,a≤j ∧ 0<j ∧ j<a+6 ∧
      (3:ℤ)^a∣(x:ℤ)-t ∧ (3:ℤ)^j∣(y:ℤ)-x ∧ (3:ℤ)^(a+5)∣z y-z x ∧
      ¬(3:ℤ)^(a+5+j)∣z y-z x:=by
  obtain ⟨f,T⟩:=P.tint
  rw [show 2*(a+6)+2=a+6+(2+(a+5)+1) by omega] at H
  obtain ⟨x,X,y,Y,j,A,J,B,E,U,K⟩:=block_pair (b:=2) (s:=4) (d:=a+5)
    (fun h t g=>exclude4 (by omega) h t g) H T W
  have C: (3:ℤ)^(a+5)∣z y-z x:=(T.diff X Y).mp U
  refine ⟨x,X,y,Y,j,A,?_,J,B,E,C,K⟩
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact K C


theorem witness4 (H:Feasible 3 6 14 z) (P:Prefix 3 6 4 z):
    ∃x:ℕ,x<729 ∧ ∃y:ℕ,y<729 ∧ ∃j:ℕ,0<j ∧ j≤5 ∧ (3:ℤ)^j∣(y:ℤ)-x ∧
      (3:ℤ)^5∣z y-z x ∧ ¬(3:ℤ)^(5+j)∣z y-z x:=by
  obtain ⟨x,X,y,Y,j,_,L,J,_,A,B,C⟩:=every4 (a:=0) (t:=0) H P (by decide)
  exact ⟨x,X,y,Y,j,L,by omega,A,B,C⟩

end Torus.Pencil.Arbor.Depth.Refract
