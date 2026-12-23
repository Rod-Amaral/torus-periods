import TorusFiveArborBranchRayHorizonCost
namespace Torus.Pencil.Arbor.Depth.BranchRay.Horizon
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
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak

theorem sight (H:Feasible 3 (m+2) (n+1) z) (T:Tint 3 (m+2) d z f)
    (S:Solid 3 m ((f ∘ put i) ∘ put o) A) (P:Prefix 3 m d (localz z i o))
    (I:i≠l) (U:A≠B) (W:0<matrix f (m+1) l B) (L:2≤m):
    ∃q:ℕ,(q:F)≠0 ∧ FlatView 3 m d q 2 (localz z i o) ∧
      ∀x<3^m,load m d (q:F) (localz z i o) x<3^(m-1):=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U) (sub_ne_zero.mpr I)
  have K:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I)).symm
  have C:0<3^m:=by positivity
  obtain ⟨y,Y,B₁⟩:=Wave.present_iff.mpr W
  have X:=put_lt o C
  obtain ⟨E,F₁⟩:=aim T X Y (I:=i) (L:=l) (S _ C) B₁ K I.symm
  obtain ⟨q,_,V,F₂⟩:=Sector.extend E F₁ (by omega:0<m+2)
  refine ⟨q,V.trans_ne R,local_view H P (put_lt l Y) E (V.trans_ne R) C L F₂,fun x X=>?_⟩
  have M:=Peak.limit H T R (i:=i) (A:=A) (put_lt o X) (S _ X)
  obtain ⟨v,N,T₀⟩:=Torus.Pencil.Trio.other I
  rw [rays_ext _ I T₀.symm N.symm,show A+r*(l-i)=B by
    rw [←neg_sub i l,mul_neg,←K];ring,load_step (H.restrict i).lip,pow_succ'] at M
  rw [V,localz]
  have J:3^m=3*3^(m-1):=by
    conv => lhs;rw [show m=m-1+1 by omega,pow_succ']
  omega

theorem bank (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (Q:PartialPrefix 3 5 5 (child z i) (f ∘ put i) A)
    (S:Solid 3 4 ((f ∘ put i) ∘ put o) A)
    (L:711≤groupSize 3 6 f A) (J:234≤matrix f 5 i A) (X:x<3^4):
    need 4 2 5 (localz z i o) x≤85:=by
  have W:=(Forge.top H T).budget.three (put_lt i (put_lt o X))
  have D:=Groups.price_step H.lip (agree_digit T A) (i:=i) (put_lt o X) (S _ X) 2
  have E:=Groups.price_step (Lip.sub H.lip i) Q (i:=o) X (S _ X) 2
  have N:=full_size S
  unfold matrix at *
  norm_num only [Nat.reducePow,Nat.reduceAdd,localz] at *
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Horizon
