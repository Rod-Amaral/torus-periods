import TorusFiveArborRiftEndgame
namespace Torus.Pencil.Arbor.Depth.Rift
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
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Quota
variable {B₁:Board}

noncomputable def make (L:F→Quorum.Poll) (f:ℕ→F):Board:=
  ⟨fun i=>(L i).win,fun i=>(L i).seen,fun i=>solidCount 4 (f ∘ put i)⟩

theorem frozen_hard (C:ConstantClass (a+1) a f):∃u:F,0<solidCount a f u:=by
  induction a generalizing f with
  | zero=>
    obtain ⟨x,_,K⟩:=C
    have H:Solid 3 1 f (f x):=fun _ Y=>K _ Y (by simp)
    exact ⟨f x,by rw [solidCount,ite_eq_left H];decide⟩
  | succ a ih=>
    obtain ⟨x,X,K⟩:=C
    obtain ⟨i,x,X₁,rfl⟩:=breakdown X
    have D:ConstantClass (a+1) a (f ∘ put i):=by
      refine ⟨x,X₁,fun y Y J=>K (put i y) (put_lt i Y) ?_⟩
      rw [dx,pow_succ']
      exact mul_dvd_mul_left _ J
    obtain ⟨u,T⟩:=ih D
    exact ⟨u,T.trans_le (Quota.part a f u i)⟩

theorem one_hard (J:6≤d) (H:Feasible 3 6 (6+(1+d+1)) z) (T:Tint 3 6 5 z f)
    (G:∀u:F,Gain 6 d z f u):∃i u:F,0<solidCount 4 (f ∘ put i) u:=by
  have P:ConstantClass 6 5 f:=by
    by_contra Q
    obtain ⟨u,E⟩:=Chord.large H T (fun r=>Chord.lower_gain (G r) J) Q
    have :=Quota.each H (G u)
    norm_num only at E
    omega
  obtain ⟨u,U⟩:=frozen_hard P
  obtain ⟨i,E⟩:=Quota.contains U
  exact ⟨i,u,E⟩

theorem all_win (H:Feasible 3 6 (6+(1+d+1)) z) (G:∀u:F,Gain 6 d z f u) (Z:Stats 5 f D)
    (u:F):0<D.win u:=by
  obtain ⟨v,w,O,Y,X⟩:=others u
  by_contra! R
  have P (i:F):D.win i≤149:=by
    have J:=Z.count i
    norm_num only at J
    have :=Z.stat.small i
    have :=Quota.each H (G i)
    omega
  have Q:=Z.stat.mass
  rw [Braid.row _ O Y X] at Q
  have :=P v
  have :=P w
  have A:=Z.stat.few v w u X O.symm Y.symm (by omega) (by omega) (by omega)
  have :=Z.stat.full u
  have N:=Z.count u
  norm_num only at N
  have :=Quota.each H (G v)
  have :=Quota.each H (G w)
  have E:=Wave.balance f 6
  rw [Braid.row _ O Y X] at E
  omega

end Torus.Pencil.Arbor.Depth.Rift
