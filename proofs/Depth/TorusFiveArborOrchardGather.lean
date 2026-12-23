import TorusFiveArborOrchardSeven
namespace Torus.Pencil.Arbor.Depth.Orchard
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
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

theorem Seven.limit (G:Seven z f A i l) (X:x<3^3) (D:3≤d) (E:b+d=7):
    need 3 b d z x≤45:=by
  have K:need 3 4 3 z x≤45:=G.tree.budget.three X
  have K₁:=K
  rw [show 4=3+1 from rfl,flow_parts] at K₁
  have K₂:need 3 3 4 z x≤45:=le_trans (Nat.le_add_left _ _) K₁
  have K₃:need 3 2 5 z x≤45:=by rw [flow_parts] at K₂;exact le_trans (Nat.le_add_left _ _) K₂
  have K₄:need 3 1 6 z x≤45:=by rw [flow_parts] at K₃;exact le_trans (Nat.le_add_left _ _) K₃
  have K₅:need 3 0 7 z x≤45:=by rw [flow_parts] at K₄;exact le_trans (Nat.le_add_left _ _) K₄
  have B:b≤4:=by omega
  interval_cases b
  · rw [show d=7 by omega];exact K₅
  · rw [show d=6 by omega];exact K₄
  · rw [show d=5 by omega];exact K₃
  · rw [show d=4 by omega];exact K₂
  · rw [show d=3 by omega];exact K

theorem Seven.budget (G:Seven z f A i l) (X:x<3^2) (C:f (put i x)=A)
    (D:3≤d) (E:b+d=7) (P:PartialPrefix 3 3 d z f A):
    need 2 b d (child z i) x≤13:=by
  have V:=price_step G.tree.good.lip P (i:=i) X C b
  rw [G.total,G.size] at V
  have :=G.limit (put_lt i X) D E
  norm_num only [Nat.reduceAdd] at V
  omega

theorem Seven.advance (G:Seven z f A i l)
    (D:3≤d) (E:b+(d+1)=7) (P:PartialPrefix 3 3 d z f A)
    (V:PartialPrefix 3 2 d (child z i) (f ∘ put i) A)
    (Q:Gain 1 (d+1) (child (child z i) l) ((f ∘ put i) ∘ put l) A):
    PartialPrefix 3 3 (d+1) z f A ∧ PartialPrefix 3 2 (d+1) (child z i) (f ∘ put i) A:=by
  obtain ⟨x,X,C,Y⟩:=G.lower Q E
  have R:PartialPrefix 3 1 d (child (child z i) l) ((f ∘ put i) ∘ put l) A:=
    fun _ X C _ U K=>(pow_dvd_pow _ (Nat.le_succ d)).trans (Q.share _ X C _ U K)
  have E₁:b+1+d=7:=by omega
  have U:=G.budget (put_lt l X) C D E₁ P
  have J:PartialPrefix 3 2 (d+1) (child z i) (f ∘ put i) A:=
    gather G.nine.good.lip V R X C (full_size G.full) (by decide:1<3) G.one
      (fun r L y Y _=>Nat.lt_succ_of_le (load_any G.nine.good.free Y L)) Y U
  have Z:=price_step G.nine.good.lip J (i:=l) X C b
  rw [G.size,full_size G.full] at Z
  have M:13≤need 2 b (d+1) (child z i) (put l x):=by norm_num only [Nat.reduceAdd] at Z;omega
  have K:=G.limit (put_lt i (put_lt l X)) D E₁
  refine ⟨Confluence.gather G.tree.good.lip P V (put_lt l X) C G.size (by decide:0<7)
    (fun _=>Nat.zero_le _) ?_ M (by exact K.trans (by decide:45≤3*13+(7+0))),J⟩
  intro r W y O B
  have N:=(surcharge G.tree.good.lip P (i:=i) (put_lt l X) C b).1
  have L:=toll_ge O (P _ (put_lt i (put_lt l X)) C _ O B) r
  rw [flow_parts] at K
  norm_num only [Nat.reduceAdd] at N L ⊢
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r W with rfl|rfl <;>omega

end Torus.Pencil.Arbor.Depth.Orchard
