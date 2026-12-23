import TorusFiveArborBranchRayFirthSeed
namespace Torus.Pencil.Arbor.Depth.BranchRay.Firth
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

theorem Beam.trio (H:Beam 1 d z) (T:Tint 3 1 d z f):
    ∃a b e:F,(∀k:F,f k.val=if k=e then b else a) ∧
      ∀t:F,groupSize 3 1 f t=count a b t:=by
  let g:F→F:=fun k=>f k.val
  have E:=pair_table (g 0) (g 1) (g 2)
  rw [tri_eta] at E
  rcases E with ⟨a,b,e,D,R⟩|⟨r,R,D,J⟩
  · exact ⟨a,b,e,D,fun t=>(val_count _ _).trans (R t)⟩
  exfalso
  have X:0<3^0:=by decide
  have C:=cross_two (i:=0) T X (show f (put 0 0)=g 0 from rfl) r
  have V (j t:F) (P:g j=t):1≤groupSize 3 0 (f ∘ put j) t:=
    card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr X,by simpa [Function.comp,put,g] using P⟩⟩
  have V₁:=V 1 (g 0+r) (by rw [←D];ring)
  have V₂:=V 2 (g 0-r) (by rw [sub_eq_iff_eq_add.mp J,show (2:F)= -1 by decide];ring)
  rw [zero_add,show (0:F)-1=2 by decide] at C
  have K:=H.cap (put_lt (0:F) X) R
  rw [load_step H.lip] at K
  norm_num at K
  omega

theorem Beam.rays_bound (H:Beam (m+1) d z) (T:Tint 3 (m+1) d z f)
    (I:0<matrix f m i A) (R:r≠0):Matrix.rays (matrix f m) i A r≤3^m:=by
  unfold matrix at I
  obtain ⟨x,X⟩:=card_pos.mp I
  obtain ⟨Y,C⟩:=mem_filter.mp X
  have K:=cross_two (i:=i) T (mem_range.mp Y) C r
  have L:=H.cap (put_lt i (mem_range.mp Y)) R
  rw [load_step H.lip] at L
  exact K.trans ((Nat.le_add_right _ _).trans L)

theorem Plane.table (G:Plane k 1 n z g)
    :
    Matrix.label (fun u=>groupSize 3 2 g u)∈Matrix.labels ∧
    (∀j u:F,matrix g 1 j u≤2) ∧
    (∀u:F,4≤groupSize 3 2 g u → ∃j:F,matrix g 1 j u=2 ∧ Peak.Both (matrix g 1) j u):=by
  have h₁:=G.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  choose a b e _ B using fun j:F=>((G.down j).beam (d:=0) (by decide)).trio (G.down j).low
  have K:matrix g 1=fun j=>Pure.count (a j) (b j):=funext (fun j=>funext (B j))
  have H:=G.beam (d:=1) (by decide)
  have T:=G.low
  have U:=Matrix.rows (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at U
  dsimp only at U
  have L (j u:F):count (a j) (b j) u=matrix (g) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at U
  have V:(fun u=>groupSize 3 2 g u)=sumcol (matrix g 1):=funext (matrix_sum g 1)
  simp_rw [matrix_sum g 1]
  apply U
  intro j u I
  refine ⟨H.rays_bound T I one_ne_zero,H.rays_bound T I (by decide),?_⟩

  intro L'
  rw [←matrix_sum]
  have V:matrix g 1 j u≤2:=(G.tips.down j).bound u
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Firth
