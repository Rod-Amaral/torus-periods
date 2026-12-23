import TorusFiveArborBranchRayTipColumns
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tips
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
open Torus.Pencil.Arbor.Depth.Tip
variable {J L H₀:ZMod 3}

theorem Hit.same (W:Hit 4 r z i x l y) (D₁:(3:ℤ)^5∣z (put l u)-z (put l y)):
    Hit 4 r z i x l u:=by
  have E:z (put l y)≡z (put l u) [ZMOD (3:ℤ)^(4+1)]:=Int.modEq_iff_dvd.mpr D₁
  rw [Hit,matchAt] at W ⊢
  apply ((E.symm.sub_right _).trans W).trans
  rw [mul_assoc,mul_assoc,show 0+1+4=4+1 by decide,pow_succ]
  apply Int.ModEq.mul_left'
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast]

theorem pack (i:F) (x:ℕ) (r:F) (ρ:ℕ→ℕ)
    (Q:∀y<3^k,(3:ℤ)^5∣z (put l (ρ y))-z (put l (ρ 0))):
    3^k∣∑y∈range (3^k),if l≠i ∧ matchAt 3 4 0 r ((put l (ρ y):ℤ)-put i x)
      (z (put l (ρ y))-z (put i x)) then 1 else 0:=by
  let χ (y:ℕ):ℕ:=if l≠i ∧ matchAt 3 4 0 r ((put l (ρ y):ℤ)-put i x)
      (z (put l (ρ y))-z (put i x)) then 1 else 0
  change 3^k∣∑y∈range (3^k),χ y
  have K:∀y∈range (3^k),χ y=χ 0:=by
    intro y Y
    have H:=Q y (mem_range.mp Y)
    have E:Hit 4 r z i x l (ρ y)↔Hit 4 r z i x l (ρ 0):=
      ⟨fun W=>W.same (by rw [←neg_sub];exact dvd_neg.mpr H),fun W=>W.same H⟩
    unfold Hit at E
    unfold χ
    simp only [E]
  rw [sum_congr rfl K,sum_const,card_range,smul_eq_mul]
  exact dvd_mul_right _ _

theorem col_pack (G:World 3 2 14 3 z f A B) (i l h:F) (y:ℕ) (Y:y<3^3):
    (3:ℤ)^5∣child z i (put l (put h y))-child z i (put l (put h 0)):=by
  have K:Lip 3 (child z i):=(G.down i).good.lip
  rw [dy K,dy (K.sub l),show (3:ℤ)^5=3*(3*3^3) by decide]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (tip_prefix G i l h 0 (by decide) y Y))
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
