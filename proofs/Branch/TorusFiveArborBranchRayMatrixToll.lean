import TorusFiveArborBranchRayMatrixPrice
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
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}

theorem two_signs (f:F→ℕ):∑r∈units 3,f r=f 1+f 2:=by
  have E:units 3={(1:F),2}:=by decide
  rw [E,sum_pair (by decide:(1:F)≠2)]

theorem flow_parts (m b d x:ℕ) (z:ℕ→ℤ):
    need m (b+1) d z x =
      Flow.toll 3 m z x d 1+Flow.toll 3 m z x d 2+need m b (d+1) z x:=by
  rw [←Flow.need_three,←Flow.need_three,Flow.need,Flow.split,two_signs]
  rfl

theorem toll_ge (Y:y<3^m) (Q:(3:ℤ)^d∣z y-z x) (r:F):
    load m d r z y≤Flow.toll 3 m z x d r:=le_gap Y Q r

theorem anchor_count (T:Tint 3 (m+1) d z f)
    (X:x<3^m) (C:f (put i x)=A) (N:h≠i) (E:U₀-A=r*(h-i)):
    groupSize 3 m (f ∘ put h) U₀≤cross m d r z i x:=
  (T.count X C N E).trans
    (single_le_sum (f:=mass 3 m d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ h))

theorem Clan.another (G:Clan z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    ∃y<3^2,next z i (put (0:F) y)≠U₀:=by
  by_contra! L
  have H:Solid 3 2 (next z i ∘ put (0:F)) U₀:=L
  have K:=G.volume Q
  have E:num z i 0 U₀=9:=full_size H
  have :=Q 0
  omega

theorem Clan.sibling (G:Clan z f A B i l x) (Q:∀h:F,num z i h U₀=6)
    (N:h≠i):18≤groupSize 3 3 (f ∘ put h) A:=by
  obtain ⟨y,Y,C⟩:=G.another Q
  let r:=(B-A)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne.symm) (sub_ne_zero.mpr N)
  have E:B-A=r*(h-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
  let o:=(U₀-next z i (put (0:F) y))/r
  have O:o≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm C)) R
  have W:U₀-next z i (put (0:F) y)=r*(o-0):=by
    rw [sub_zero];exact (mul_div_cancel₀ _ R).symm
  have K:=anchor_count G.color (i:=0) Y rfl O W
  have L:=anchor_count G.node.tint (i:=i) (put_lt 0 Y) (G.all _ (put_lt 0 Y)) N E
  have V:=load_any (d:=3) G.node.good.free (put_lt i (put_lt 0 Y)) R
  rw [load_step G.node.good.lip,load_step G.good.lip] at V
  have F₁:groupSize 3 2 (next z i ∘ put o) U₀=6:=Q o
  have :=(G.node.binary.down h).total G.node.ne
  norm_num at V this
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
