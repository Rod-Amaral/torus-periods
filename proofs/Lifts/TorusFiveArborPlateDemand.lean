import TorusFiveArborPlateRooms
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

theorem here (I:i∈E) (f:ι→Point):i∈box E f i:=mem_box.mpr ⟨I,Along.refl _ _ _⟩

theorem same_box (N:Along f 3 i j):box E f j=box E f i:=by
  ext u
  rw [mem_box,mem_box]
  exact and_congr_right (fun _=>⟨N.join,N.rev.join⟩)

theorem same_cost (N:Along f 3 i j) (d:Option (ZMod 3)):
    crossCount E f j d=crossCount E f i d:=by
  obtain ⟨A,B⟩:=(level_one d).mp N
  rw [crossCount,stripe_eq B.symm,←A,crossCount]

theorem budget (C:Cap 27 27 f) (I:i∈E) (d:Option (ZMod 3)):
    crossCount E f i d+∑j∈(box E f i).erase i,toll f i j d≤9:=by
  have B:=here I f
  rw [box_eq d] at B ⊢
  exact total (projected C d i) B

theorem combined (C:Cap 27 27 f) (I:i∈E):
    (∑d:Option (ZMod 3),crossCount E f i d)+
    (∑j∈(box E f i).erase i,∑d:Option (ZMod 3),toll f i j d)≤36:=by
  rw [sum_comm (s:=(box E f i).erase i),←sum_add_distrib]
  exact (sum_le_sum (s:=univ) (fun d _=>budget C I d)).trans (by decide)

theorem demand (C:Cap 27 27 f) (I:i∈E) (L:S⊆(box E f i).erase i)
    (Q:∀j∈S,Along f 9 i j):E.card+2*(box E f i).card+6*S.card≤39:=by
  let T:=(box E f i).erase i
  have B:∑j∈T,(3+(if j∈S then 6 else 0))≤
      ∑j∈T,∑d:Option (ZMod 3),toll f i j d:=by
    apply sum_le_sum
    intro j J
    split
    next U=>
      obtain ⟨d,D⟩:=(Q _ U).nine
      exact le_trans D.ge (single_le_sum (f:=toll f i j) (fun _ _=>Nat.zero_le _) (mem_univ d))
    exact (mem_box.mp (mem_erase.mp J).2).2.three
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,
    show T.filter (fun j=>j∈S)=S from by ext;simp only [mem_filter,and_iff_right_iff_imp];exact @L _,
    smul_eq_mul,smul_eq_mul] at B
  have M:=combined C I
  have P:=rooms E f i
  have V:T.card=(box E f i).card-1:=card_erase_of_mem (here I f)
  unfold T at B V
  omega

theorem two_only (C:Cap 27 27 f) (H:22≤E.card)
    (I:i∈E) (J:j∈E) (W:w∈E) (D:i≠j) (N:i≠w) (R:j≠w)
    (P:Along f 9 i j) (Q:Along f 9 i w):False:=by
  have B (y:ι) (V:Along f 9 i y):Along f 3 i y:=
    ⟨(by decide:((3:ℕ):ℤ)∣(9:ℕ)).trans V.1,(by decide:((3:ℕ):ℤ)∣(9:ℕ)).trans V.2⟩
  have L:({j,w}:Finset ι)⊆(box E f i).erase i:=by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_erase.mpr ⟨D.symm,mem_box.mpr ⟨J,B _ P⟩⟩,
      mem_erase.mpr ⟨N.symm,mem_box.mpr ⟨W,B _ Q⟩⟩⟩
  have U:=demand C I L (by simp [P,Q])
  have V:=card_le_card L
  rw [card_pair R,card_erase_of_mem (here I f)] at V
  rw [card_pair R] at U
  omega

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
