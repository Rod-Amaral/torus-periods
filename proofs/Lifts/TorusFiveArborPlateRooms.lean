import TorusFiveArborPlateView
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}

namespace Plate
open Torus.Tree
variable {i j l x y:ι} {S T U V:Finset ι} {α β γ μ ν ξ:ZMod 3} {f:ι→Point}

open Torus.Compression.SectionLine
variable {d:Option (ZMod 3)} {r:ZMod 3} {L:ℕ}

def toll (f:ι→Point) (i j:ι) (d:Option (ZMod 3)):ℕ:=cost (first f d) (tag f d) i j

theorem rooms (E:Finset ι) (f:ι→Point) (i:ι):
    E.card≤(box E f i).card+∑d:Option (ZMod 3),crossCount E f i d:=by
  let L:=fun d=>other (stripe E f d i) (first f d) (residue (first f d) i)
  have V:E⊆box E f i ∪ univ.biUnion L:=by
    intro x X
    by_cases Q:Along f 3 i x
    · exact mem_union_left _ (mem_box.mpr ⟨X,Q⟩)
    have A:Along f 1 i x:=by simp [Along]
    obtain ⟨d,D⟩:=A.pick
    have B:residue (side f d) i=residue (side f d) x:=residue_eq.mpr (by simpa using D)
    apply mem_union_right
    exact mem_biUnion.mpr ⟨d,mem_univ _,mem_other.mpr ⟨mem_stripe.mpr ⟨X,B.symm⟩,
      fun T=>Q ((level_one d).mpr ⟨T.symm,B⟩)⟩⟩
  exact (card_le_card V).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem tag_eq (Q:residue (side f d) i=residue (side f d) j):
    residue (tag f d) i=residue (tag f d) j ↔ depth (side f d) i=depth (side f d) j:=by
  rw [residue_eq,depth_eq,reduced_eq Q,show (9:ℤ)=3*3 by decide,
    mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)]
  rfl

theorem Along.nine (Q:Along f 9 i j):∃d:Option (ZMod 3),toll f i j d=9:=by
  obtain ⟨d,D⟩:=Q.pick
  obtain ⟨A,B⟩:=(level_two d).mp Q
  refine ⟨d,cost_nine A (depth_eq.mpr ?_)⟩
  rw [reduced_eq (shallow B)] at D
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp D

theorem Along.pair (Q:Along f 3 i j) (N:¬Along f 9 i j):
    ∃d:Option (ZMod 3),LocalPair (first f d) (tag f d) i j:=by
  obtain ⟨d,D⟩:=Q.pick
  obtain ⟨A,B⟩:=(level_one d).mp Q
  have K:depth (side f d) i=depth (side f d) j:=depth_eq.mpr D
  exact ⟨d,A,(tag_eq B).mpr K,fun V=>N ((level_two d).mpr ⟨V,K⟩)⟩

theorem Along.three (Q:Along f 3 i j):
    3≤∑d:Option (ZMod 3),toll f i j d:=by
  by_cases N:Along f 9 i j
  · obtain ⟨d,V⟩:=N.nine
    exact le_trans (by omega:3≤toll f i j d)
      (single_le_sum (f:=toll f i j) (fun _ _=>Nat.zero_le _) (mem_univ d))
  obtain ⟨d,U⟩:=Q.pair N
  exact le_trans (cost_three U.col U.tag U.apart).ge
    (single_le_sum (f:=toll f i j) (fun _ _=>Nat.zero_le _) (mem_univ d))

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
