import TorusFiveArborBranchRayMatrixTrio
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}

def sumcol (M:F→F→ℕ) (u:F):ℕ:=M 0 u+M 1 u+M 2 u

def matrix (f:ℕ→F) (m:ℕ) (j u:F):ℕ:=groupSize 3 m (f ∘ put j) u

def rays (M:F→F→ℕ) (j u r:F):ℕ:=M (j+1) (u+r)+M (j-1) (u-r)

def label (M:F→ℕ):ℕ:=100*M 0+10*M 1+M 2

def labels:List ℕ:=[36,45,54,63,126,144,162,216,261,306,360,405,414,441,450,504,540,603,612,621,630]

theorem matrix_sum (f:ℕ→F) (m:ℕ) (u:F):
    groupSize 3 (m+1) f u=sumcol (matrix f m) u:=by
  rw [row_sum (i:=0) m f u (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    ←add_assoc]
  rfl

theorem rays_bound (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (I:0<matrix f m i A) (R:r≠0):rays (matrix f m) i A r≤3^m:=by
  unfold matrix at I
  obtain ⟨x,X⟩:=card_pos.mp I
  obtain ⟨Y,C⟩:=mem_filter.mp X
  have K:=cross_two (i:=i) T (mem_range.mp Y) C r
  have L:=load_any (d:=d) H.free (put_lt i (mem_range.mp Y)) R
  rw [load_step H.lip] at L
  exact K.trans ((Nat.le_add_right _ _).trans L)

theorem row_data (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 (d+1) z f):
    ∃a b:F→F,matrix f 1=fun j=>count (a j) (b j):=by
  choose a b e _ K using fun j:F=>trio_pair (H.restrict j) (T.down H.lip j)
  exact ⟨a,b,funext (fun j=>funext (K j))⟩

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem rows:∀a b c d e f:F,let A:=tri a b c
    let B:=tri d e f
    let M:=fun j=>count (A j) (B j)
    (∀j u:F,0<M j u → rays M j u 1≤3 ∧ rays M j u 2≤3 ∧ (3≤M j u → sumcol M u≤3)) →
    label (sumcol M)∈labels ∧ (∀j u:F,M j u≤2) ∧
      (∀u:F,4≤sumcol M u → ∃j:F,M j u=2 ∧ 0<rays M j u 1 ∧ 0<rays M j u 2):=by decide +kernel

theorem Clan.rows (G:Clan z f A B i l x) (h:F):
    let g:=next z i ∘ put h
    label (matrix (next z i) 2 h)∈labels ∧ (∀j u:F,matrix g 1 j u≤2) ∧
      (∀u:F,4≤sumcol (matrix g 1) u → ∃j:F,matrix g 1 j u=2 ∧ 0<rays (matrix g 1) j u 1 ∧ 0<rays (matrix g 1) j u 2):=by
  intro g
  have H:=G.good.restrict h
  have T:=G.color.down G.good.lip h
  obtain ⟨a,b,K⟩:=row_data H T
  have U:=Matrix.rows (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at U
  dsimp only at U
  have L (j u:F):count (a j) (b j) u=matrix (next z i ∘ put h) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at U
  have V:matrix (next z i) 2 h=sumcol (matrix g 1):=funext (matrix_sum g 1)
  rw [V]
  apply U
  intro j u I
  refine ⟨rays_bound H T I one_ne_zero,rays_bound H T I (by decide),?_⟩
  intro Q
  rw [←matrix_sum]
  exact G.trio (h:=h) (o:=j) (Groups.enough Q)
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
