import TorusFiveArborBranchRayPureShadow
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
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}

def Echo (z:ℕ→ℤ) (i:F) (e:F→F) (w:ℕ) (o h:F) (q:ℕ):Prop:=
  fits 3 3 2 q ((lone i e o:ℤ)-w) (z (lone i e o)-z w) ∧
  fits 3 3 2 q ((lone i e h:ℤ)-lone i e o) (z (main i e)-z (lone i e o))

theorem echo (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0) (W:A-B=r*(i-l))
    (o h:F) (F₁:U₀-V=r*(h-o)):
    ∃q:ℕ,(q:F)=r ∧ Echo z i E₀ (put l x) o h q:=by
  have K:=put_lt (a:=1) o (E₀ o).val_lt
  obtain ⟨L,P⟩:=aim G.tint (I:=i) (L:=l) K X (S _ K) C W N
  obtain ⟨q,_,Q,T⟩:=Sector.extend L P (by decide:0<3)
  exact ⟨q,Q,T,virtual G S D J N X (by rw [Q];exact R) (by rw [Q];exact F₁) T⟩

theorem precision (N:h≠o)
    (K:Echo z i E₀ x o h q) (L:Echo z i E₀ y o h q'):
    (3:ℤ)^2∣(q':ℤ)-q:=by
  let v:ℤ:=(put h (E₀ h).val:ℤ)-put o (E₀ o).val
  have B:Exact 3 0 v:=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [v,put_cast,eq_comm] using N
  have Z (t:ℕ) (P:fits 3 3 2 t ((lone i E₀ h:ℤ)-lone i E₀ o)
      (z (main i E₀)-z (lone i E₀ o))):
      fits 3 2 3 t v (z (main i E₀)-z (lone i E₀ o)):=by
    rw [fits,lone,lone,pos,pos,dx] at P
    rw [fits,lone,pos,show 2+3=3+2 by decide]
    convert P using 1
    unfold v
    ring
  exact precise B (Z q K.2) (Z q' L.2)

end Torus.Pencil.Arbor.Depth.BranchRay.Pure
