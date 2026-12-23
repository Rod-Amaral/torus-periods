import TorusFiveArborBranchRayPrismSide
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}

structure Window (z:ℕ→ℤ) (f:ℕ→F) (A B i l r:F):Prop where
  feasible:Feasible 3 5 13 z
  trits:Tint 3 5 4 z f
  budget:Flow.Budget 3 4 2 5 5 z
  all:Solid 3 4 (f ∘ put i) A
  ne:l≠i
  trit:∃y<3^4,f (put l y)=B
  sign:r≠0
  line:A-B=r*(i-l)

theorem Window.good (G:Window z f A B i l r):Feasible 3 4 12 (child z i):=
  G.feasible.restrict i

theorem Window.fee (G:Window z f A B i l r):Flow.Budget 3 3 3 4 5 (child z i):=
  G.budget.down G.feasible (prefix_tint G.trits) i

theorem Window.color (G:Window z f A B i l r):Tint 3 4 4 (child z i) (sky z i):=by
  intro u U v Y
  have E:=(G.trits.diff (put_lt i U) (put_lt i Y)).mp ((G.all _ U).trans (G.all _ Y).symm)
  obtain ⟨w,Q,R⟩:=tint_diff (p:=3) E
  have W:w ≡ (tint 3 5 z (put i v)).val - ((tint 3 5 z (put i u)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.feasible.lip] at Q
  norm_num at Q
  have K:child z i v-child z i u=3^4*w:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem Window.restrict (G:Window z f A B i l r) (X:x<3^4):
    groupSize 3 4 (f ∘ put l) B+3*load 4 4 r (child z i) x≤81:=by
  have K:=anchor_count G.trits (i:=i) X (G.all _ X) G.ne (r:=r) (U₀:=B)
    (by linear_combination -G.line)
  have P:=load_any (d:=4) G.feasible.free (put_lt i X) G.sign
  rw [load_step G.feasible.lip] at P
  exact (Nat.add_le_add_right K _).trans P

theorem Window.edge (G:Window z f A B i l r) (X:x<3^4):load 4 4 r (child z i) x<27:=by
  obtain ⟨y,Y,C⟩:=G.trit
  have D:0<groupSize 3 4 (f ∘ put l) B:=card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,C⟩⟩
  have :=G.restrict X
  omega

theorem Window.image_le (G:Window z f A B i l r)
    (Q:U⊆range 81)
    (V:∀u∈U,∀v∈U,sky z i v-sky z i u=r*((v:F)-u)):
    U.card≤27:=by
  by_cases Z:U.Nonempty
  · obtain ⟨u,F₁⟩:=Z
    have H:=mem_range.mp (Q F₁)
    obtain ⟨y,Y,E⟩:=G.trit
    obtain ⟨K,L⟩:=aim G.trits (I:=i) (L:=l) H Y (G.all _ H) E G.line G.ne
    have D:U.image (put i)⊆range 243:=by
      intro v W
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W
      exact mem_range.mpr (put_lt (a:=4) i (mem_range.mp (Q Y)))
    rw [←card_image_of_injective U (put_injective i)]
    apply projection G.feasible.free (put_lt (a:=4) l Y) K G.sign L (by decide:1<5) (by decide) D
    intro v W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact Sector.transfer G.feasible.lip i ⟨by simp,line_match G.color H
      (mem_range.mp (Q Y)) (V u F₁ y Y)⟩
  rw [not_nonempty_iff_eq_empty.mp Z]
  decide

theorem Window.diagonal (G:Window z f A B i l r) (h:F):
    Matrix.diagonal (matrix (sky z i) 3) h r ≤27:=by
  let g:=sky z i
  have K:groupSize 3 4 (fun x:ℕ=>g x-r*x) h≤27:=by
    apply G.image_le (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 3 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    Peak.tilted,Peak.tilted,Peak.tilted,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K

theorem Window.side (G:Window z f A B i l r):Side (child z i) (sky z i) r:=by
  refine ⟨G.good,G.color,G.fee,G.sign,fun _ X=>G.edge X,?_⟩
  intro u
  have P:=Zebra.diagonal_sum (matrix (sky z i) 3) G.sign (fun h=>col_sum (sky z i ∘ put h) 3)
  have :=G.diagonal 0;have :=G.diagonal 1;have :=G.diagonal 2
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;>omega
end Torus.Pencil.Arbor.Depth.BranchRay.Prism
