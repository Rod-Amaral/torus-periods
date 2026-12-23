import TorusFiveArborBranchRayInletCount
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

theorem coverage_le (K:k≤m) (V:∀u∈U,u<p^m):U.card≤Reciprocal.coverage p k U*p^(m-k):=by
  let t:=fun x:ℕ=>x%p^k
  change _≤(U.image t).card*_
  rw [card_eq_sum_card_image t U,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro u W
  obtain ⟨x,_,rfl⟩:=mem_image.mp W
  have P:(U.filter (fun y=>t y=t x))⊆(range (p^m)).filter
      (fun y:ℕ=>(p:ℤ)^k∣(y:ℤ)-x):=by
    intro y Y
    obtain ⟨Z,L⟩:=mem_filter.mp Y
    refine mem_filter.mpr ⟨mem_range.mpr (V y Z),?_⟩
    rw [←Nat.cast_pow,←Nat.modEq_iff_dvd]
    exact Eq.symm L
  exact (card_le_card P).trans (Tree.residue_size K x).le

theorem coverage_full (K:k≤m) (V:∀u∈U,u<p^m) (L:Reciprocal.coverage p k U*p^(m-k)≤U.card)
    (X:x∈U) (Y:y<p^m) (D:(p:ℤ)^k∣(y:ℤ)-x):y∈U:=by
  by_contra N
  have J:y%p^k=x%p^k:=by
    rw [←Nat.cast_pow,←Nat.modEq_iff_dvd] at D
    exact Eq.symm D
  have M:Reciprocal.coverage p k (insert y U)=Reciprocal.coverage p k U:=by
    unfold Reciprocal.coverage
    rw [image_insert,insert_eq_of_mem (mem_image.mpr ⟨x,X,J.symm⟩)]
  have C:∀u∈insert y U,u<p^m:=by
    intro u W
    rcases mem_insert.mp W with rfl|W
    · exact Y
    exact V u W
  have E:=coverage_le (p:=p) K C
  rw [M,card_insert_of_notMem N] at E
  omega

theorem bound (G:Cup 2 3 3 5 z f) (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (U:A≠B)
    (E:matrix f 3 l B=9):Reciprocal.coverage 3 3 (Reciprocal.painted 3 l f B)≤3:=by
  obtain ⟨g,T⟩:=(prefix_tint (Foray.next_tint G.good.lip G.tint S)).tint
  obtain ⟨r,a,b,P,J,D,V⟩:=six G S I U (by omega) T
  have M:matrix g 2 0 b=3:=by
    have H₀:matrix g 2 0 a+matrix g 2 0 b=9:=(D.down 0).total J
    have :=V 0
    omega
  let s:=(B-A)/(l-i)
  have R:s≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=s*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have L:0<Matrix.rays (matrix f 3) i A s:=by
    obtain ⟨h,J₀,L⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I L.symm J₀.symm,show A+s*(l-i)=B by rw [←K];ring]
    omega
  have W:=Foray.line_eq G.good G.tint S R L T 0 b
  obtain ⟨x,X,Q⟩:=Peak.hit P.good.lip T (i:=0) (A:=b) (by omega) s
  have B₁:Reciprocal.Block 3 1 3 (put i) z (child z i):=
    (Reciprocal.Block.same 3 3 (child z i)).prepend G.good.lip
  have F₁:=Reciprocal.color_bound (j:=1) (a:=2) G.tint S I K G.good.free R B₁
    (by decide) X (put_cast _ _)
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
