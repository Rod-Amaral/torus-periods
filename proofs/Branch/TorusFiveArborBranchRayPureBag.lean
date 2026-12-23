import TorusFiveArborBranchRayPureTint
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

def count (a b u:F):ℕ:=(if a=u then 2 else 0)+(if b=u then 1 else 0)

def tri (a b c:F):F→F:=fun j=>if j=0 then a else if j=1 then b else c

theorem tri_eta (g:F→F):tri (g 0) (g 1) (g 2)=g:=by
  funext k
  rcases Torus.Pencil.Trio.cases3 k with rfl|rfl|rfl <;>
    simp [tri,show (2:F)≠0 by decide,show (2:F)≠1 by decide]

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem pair_table:∀u v w:F,let g:=tri u v w
    (∃a b e:F,(∀k:F,g k=if k=e then b else a) ∧
      ∀t:F,#(univ.filter fun k=>g k=t)=count a b t) ∨
    (∃r:F,r≠0 ∧ g 1-g 0=r ∧ g 2-g 0=r*2):=by decide +kernel

theorem val_count (g:ℕ→F) (t:F):
    groupSize 3 1 g t=#(univ.filter fun k:F=>g k.val=t):=by
  unfold groupSize
  apply card_bij' (fun x : ℕ=>fun _=>(x:F)) (fun k:F=>fun _=>k.val)
  · intro x X
    obtain ⟨V,Y⟩:=mem_filter.mp X
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rwa [ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using mem_range.mp V)]
  · intro k K
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt k),(mem_filter.mp K).2⟩
  · intro x X
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using mem_range.mp (mem_filter.mp X).1)]
  intro k _
  exact ZMod.natCast_zmod_val k

theorem cross_two (T:Tint 3 (m+1) d z f) (X:x<3^m) (C:f (put i x)=A) (r:F):
    groupSize 3 m (f ∘ put (i+1)) (A+r) + groupSize 3 m (f ∘ put (i-1)) (A-r) ≤
    cross m d r z i x:=by
  have K:=T.count (l:=i+1) (B:=A+r) X C (by simp) (r:=r) (by ring)
  have L:=T.count (l:=i-1) (B:=A-r) X C (by simp) (r:=r) (by ring)
  apply (Nat.add_le_add K L).trans
  have N:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) i
  rw [←sum_pair N]
  exact sum_le_sum_of_subset (subset_univ _)

theorem trio_pair (H:Feasible 3 1 n z) (T:Tint 3 1 d z f):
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
  have K:=load_any (d:=d) H.free (put_lt (0:F) X) R
  rw [load_step H.lip] at K
  norm_num at K
  omega

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem finite : ∀u₁ u₂ u₃ v₁ v₂ v₃ r:F,
    let g:=tri u₁ u₂ u₃
    let h:=tri v₁ v₂ v₃
    let M:=fun j:F=>count (g j) (h j)
    r≠0→
    (∀u:F,M 0 u+M 1 (u+r)+M 2 (u-r)≤3)→
    (∀j u:F,0<M j u→M (j+1) (u-r)+M (j-1) (u+r)≤3)→
    (∀j:F,g j=g 0) ∧ (∀j:F,h j=h 0):=by decide +kernel
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
