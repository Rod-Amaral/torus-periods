import TorusFiveArborRefractScale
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

theorem bottom (H:Feasible 3 (k+1) n z) (T:Tint 3 (k+1) 0 z f) (Q:¬ConstantClass 1 0 f):
    ∃D:Quorum.Poll,Quorum.Model 0 f D:=by
  obtain ⟨x,X,V⟩:∃x,x<3^1 ∧ f x≠f 0:=by
    by_contra! L
    exact Q ⟨0,by decide,fun y Y _=>L y Y⟩
  have E:0<groupSize 3 1 f (f x):=Wave.present_iff.mp ⟨x,X,rfl⟩
  have R:0<groupSize 3 1 f (f 0):=Wave.present_iff.mp ⟨0,by decide,rfl⟩
  have W (u:F) (P:0<groupSize 3 1 f u):3^k≤groupSize 3 (k+1) f u:=by
    rw [scale (t:=0) H.lip T u]
    exact Nat.le_mul_of_pos_right _ P
  have D:Woven k (f x) (f 0) 0 f:=⟨W _ E,W _ R⟩
  have B:Binary 1 f (f x) (f 0):=
    fun y Y=>D.binary V H T y (Y.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have K:=B.total V
  norm_num only at K
  by_cases L:groupSize 3 1 f (f x)=2
  · exact ⟨_,Quorum.scored V B L (by omega)⟩
  exact ⟨_,Quorum.scored V.symm (fun _ X=>(B _ X).symm) (by omega) (by omega)⟩


theorem first (H:Feasible 3 (k+1) n z) (T:Tint 3 (k+1) 0 z f):∃D:Quorum.Poll,Stats 0 f D:=by
  by_cases Q:ConstantClass 1 0 f
  · obtain ⟨x,_,S⟩:=Q
    exact ⟨_,same_stats (u:=f x) (fun y Y=>S _ Y (by simp))⟩
  obtain ⟨D,G⟩:=bottom H T Q
  have Z (u:F):solidCount 0 f u=0:=by
    rw [solidCount]
    split
    · rename_i S
      exact (Q ⟨0,by decide,fun y Y _=>(S y Y).trans (S _ (by decide)).symm⟩).elim
    rfl
  exact ⟨D,scale_free G.scale Z,G.win,G.seen,fun u=>by rw [Z,add_zero];exact G.count u⟩


theorem rows (H:Feasible 3 (k+a+2) n z) (T:Tint 3 (k+a+2) (a+1) z f)
    (G:∀u:F,Gain (k+a+2) (a+2) z f u)
    (P:∀i:F,Stats a (f ∘ put i) (L i)):
    Bloom.Table (3^a) L (fun i=>solidCount a (f ∘ put i)):=by
  have J:a+2≤k+a+2:=by omega
  exact matrix (view J le_rfl H T G) (trim_tint T J) (fun u=>shorten (G u) J) P

theorem stats (H:Feasible 3 (k+a+1) n z) (T:Tint 3 (k+a+1) a z f)
    (G:∀u:F,Gain (k+a+1) (a+1) z f u):
    ∃D:Quorum.Poll,Stats a f D:=by
  induction a generalizing n z f with
  | zero=>exact first H T
  | succ a ih=>
    have H₁:=H.raise_height (Nat.le_succ n)
    have E (i:F):∃D:Quorum.Poll,Stats a (f ∘ put i) D:=
      ih (H₁.restrict i) (T.down H.lip i)
        (fun u=>lower_gain ((G u).down i) (by omega))
    choose L P using E
    exact ⟨_,Bloom.join P (rows H T G P)⟩

end Torus.Pencil.Arbor.Depth.Refract
