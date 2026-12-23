import TorusFiveArborBranchRayTileCharge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

theorem notice (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (P:∀h u:F,matrix (Matrix.next z i) 2 h u=if u=U₀-r'*h then 1 else 4):
    Function.Injective (fun j:F=>(U₀-r'*j)-r*j):=by
  have K:r'≠ -r:=by
    intro W
    have D:=G.lines R E U₀
    rw [diagonal,P,P,P,W] at D
    have J:U₀- -r*2=U₀-r:=by rw [show (2:F)= -1 by decide];ring
    rw [J] at D
    simp at D
  intro u v
  exact (show ∀a b c u v:F,b≠ -c → a-b*u-c*u=a-b*v-c*v → u=v by decide)
    U₀ r' r _ _ K

theorem same_direction (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l))
    (G':Clan z f A B i h y) (R₁:β≠0) (E₁:A-B=β*(i-h))
    (P:cyclic441 (matrix (Matrix.next z i) 2) r'):r=β:=by
  obtain ⟨u,M⟩:=P
  obtain ⟨a,e,D⟩:=build G (E₀:=fun j=>u-r'*j) M
  choose v W using D.point
  have T:=moment G R E D (notice G R E M) W 1
  have T₁:=moment G' R₁ E₁ D (notice G' R₁ E₁ M) W 1
  have F₁:=Int.modEq_iff_dvd.mp (T.symm.trans T₁)
  rw [show (1:F).val=1 by decide,Nat.cast_one,mul_one,mul_one,←mul_sub,
    show (243:ℤ)=81*↑(3:ℕ) by decide] at F₁
  have K:=(mul_dvd_mul_iff_left (by decide:(81:ℤ)≠0)).mp F₁
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at K
  simpa using K

theorem only_one (G:Clan z f A B i l x) (P:cyclic441 (matrix (Matrix.next z i) 2) r')
    (N:h≠i) (L:h≠l):Solid 3 3 (f ∘ put h) A:=by
  intro y Y
  apply (G.node.binary _ (put_lt h Y)).resolve_right
  intro W
  have G':Clan z f A B i h y:=⟨G.node,G.all,N,Y,W,G.budget⟩
  let r:=(A-B)/(i-l)
  let t:=(A-B)/(i-h)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have T:t≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr N.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  have F₁:A-B=t*(i-h):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  have K:=same_direction G R E G' T F₁ P
  rw [←K] at F₁
  exact L (sub_right_inj.mp (mul_left_cancel₀ R (F₁.symm.trans E)))
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
