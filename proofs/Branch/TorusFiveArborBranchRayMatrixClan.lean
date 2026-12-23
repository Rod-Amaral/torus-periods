import TorusFiveArborBranchRayApexNoShift
import TorusFiveArborBranchRayFlowUpper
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

structure Clan (z:ℕ→ℤ) (f:ℕ→F) (A B i l:F) (x:ℕ):Prop where
  node:Node 3 z f A B
  all:Solid 3 3 (f ∘ put i) A
  ne:l≠i
  ext:x<27
  opp:f (put l x)=B
  budget:Flow.Budget 3 3 3 4 5 z

theorem prefix_tint (T:Tint 3 m d z f):Prefix 3 m d z:=by
  intro u U v Y
  have E:=(T _ U _ Y)
  exact (Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ d)) E).dvd_iff.mpr (dvd_mul_right _ _)

def next (z:ℕ→ℤ) (i:F):ℕ→F:=tint 3 4 z ∘ put i

theorem Clan.good (G:Clan z f A B i l x):Feasible 3 3 11 (child z i):=
  G.node.good.restrict i

theorem Clan.fee (G:Clan z f A B i l x):Flow.Budget 3 2 4 3 5 (child z i):=
  G.budget.down G.node.good (prefix_tint G.node.tint) i

theorem Clan.prefix (G:Clan z f A B i l x):Prefix 3 3 3 (child z i):=
  fun _ U _ Y=>((G.node.tint.down G.node.good.lip i).diff U Y).mp ((G.all _ U).trans (G.all _ Y).symm)

theorem Clan.color (G:Clan z f A B i l x):Tint 3 3 3 (child z i) (next z i):=by
  intro u U v Y
  have E:=(G.node.tint.diff (put_lt i U) (put_lt i Y)).mp ((G.all _ U).trans (G.all _ Y).symm)
  obtain ⟨w,Q,R⟩:=tint_diff (p:=3) E
  have W:w ≡ (tint 3 4 z (put i v)).val - ((tint 3 4 z (put i u)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.node.good.lip] at Q
  norm_num at Q
  have K:child z i v-child z i u=3^3*w:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem Clan.room (G:Clan z f A B i l x):Room 3 2 3 (child z i):=
  (G.node.tint.open_at G.node.good (i:=i) G.ne G.ext
    (A:=A) (fun W=>G.node.ne (W.symm.trans G.opp))).fill G.all

theorem Clan.variant (G:Clan z f A B i l x) (h:F):¬Solid 3 3 (next z i) h:=by
  intro S
  apply Block.impossible (z:=z) (f:=f) (A:=A) (B:=B) (i:=i) (l:=l) (x:=x)
  exact ⟨G.node,G.all,fun _ U _ Y=>(G.color.diff U Y).mp ((S _ U).trans (S _ Y).symm),
    G.ne,G.ext,G.opp⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
