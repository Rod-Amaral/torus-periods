import TorusFiveArborBranchRayInletPanel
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

theorem Patch.ray3 (G:Patch z g r) (Y:∀j:F,matrix g 2 j A=6) (i s:F) (R:s≠0):
    Matrix.rays (matrix g 2) i A s=3:=by
  have E:=Passage.full_sums g A i 2
  have C:groupSize 3 3 g A=18:=by rw [matrix_sum,sumcol,Y,Y,Y]
  rw [Y,C] at E
  have D:=G.diag i A
  rw [Y] at D
  norm_num only [Nat.reducePow,Nat.reduceAdd] at E
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r G.nz with V|V <;>
    rcases (show ∀s:F,s≠0 → s=1 ∨ s=2 by decide) s R with W|W <;>
      rw [V] at D <;> rw [W] <;> omega

theorem Patch.tone (G:Patch z g r) (Y:∀j:F,matrix g 2 j A=6) (i:F):
    PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  have D:4≤matrix g 2 i A:=by rw [Y];decide
  obtain ⟨j,J,V⟩:=(G.rows i).2.2 _ D
  let c:=tint 3 3 (child z i)
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have S:=Peak.pair_rise H T V
  have K:0<(Matrix.setOf (g ∘ put i) A j).card:=by rw [Matrix.size,J];decide
  obtain ⟨u,U⟩:=card_pos.mp K
  have Z:Matrix.Frame (g ∘ put i) c A r j (c u):=by
    refine ⟨G.nz,?_,?_,fun _ I=>Peak.tone H.lip S U I,?_⟩
    · rw [Matrix.size,J,row_sum (i:=j) 1 _ _ zero_ne_one]
      have L:∀h:F,groupSize 3 1 ((g ∘ put i) ∘ put h) A≤2:=fun h=>(G.rows i).2.1 _ _
      have :=L j;have :=L (j+1);have :=L (j-1);omega
    · intro k;rw [Matrix.size,Matrix.size,J];exact (G.rows i).2.1 _ _
    intro x X C
    have Q:=G.strict _ (put_lt i X)
    rw [load_step G.good.lip] at Q
    have Q₁:=cross_two G.color (i:=i) (A:=A) X C r
    change Matrix.rays (matrix g 2) i A r≤_ at Q₁
    have P:=Peak.limit G.good G.color (neg_ne_zero.mpr G.nz) (i:=i) (A:=A) X C
    rw [G.ray3 Y i _ G.nz] at Q₁
    rw [G.ray3 Y i _ (neg_ne_zero.mpr G.nz)] at P
    have L:=(ray_load T X C r)
    have L':=(ray_load T X C (-r))
    change 3*(ray _ (tint 3 3 (child z i)) _ _ _).card<matrix g 2 i A ∧
      3*(ray _ (tint 3 3 (child z i)) _ _ _).card≤matrix g 2 i A
    rw [Y]
    norm_num only [Nat.reducePow,Nat.reduceAdd] at P L L'
    omega
  intro x X C y Y L
  exact equal_tint ((T.diff X Y).mp (C.trans L.symm)) ((Z.agree Y L).trans (Z.agree X C).symm)

theorem Patch.press (G:Patch z g r) (Y:∀j:F,matrix g 2 j A=6) (i:F):
    ∃y<3^2,g (put i y)=A ∧ 33≤need 3 3 4 z (put i y):=by
  have P:Peak.Both (matrix g 2) i A:=by
    unfold Peak.Both
    rw [G.ray3 Y i 1 one_ne_zero,G.ray3 Y i 2 (by decide)]
    decide
  have D:4≤matrix g 2 i A:=by rw [Y];decide
  obtain ⟨j,J,V⟩:=(G.rows i).2.2 _ D
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have W:PartialPrefix 3 1 4 (localz z i j) ((g ∘ put i) ∘ put j) A:=by
    apply Peak.raise (Peak.pair_rise H T V)
    intro s R x X C
    have U:=Peak.blocked G.good G.color P R (put_lt j X) C
    rw [load_step H.lip] at U
    norm_num [localz] at U ⊢
    omega
  obtain ⟨y,Y₁,C,A₁⟩:=Peak.pay_two (H.restrict j).lip W J
  have E:=Groups.price_step H.lip (G.tone Y i) (i:=j) Y₁ C 3
  have F₁:=Groups.price_step G.good.lip (agree_digit G.color A) (i:=i) (put_lt j Y₁) C 3
  have K:groupSize 3 3 g A=18:=by rw [matrix_sum,sumcol,Y,Y,Y]
  have I:=Y i
  refine ⟨_,put_lt j Y₁,C,?_⟩
  unfold matrix at I J
  norm_num only [Nat.reducePow,Nat.reduceAdd,localz] at *
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
