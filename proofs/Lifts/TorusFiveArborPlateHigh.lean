import TorusFiveArborPlateZero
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

theorem load_needed (I:i∈E) (L:S⊆(box E f i).erase i)
    (Q:∀j∈S,Along f 9 i j):3*(box E f i).card+6*S.card≤(∑d:Option (ZMod 3),loadInside E f i d)+3:=by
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
  unfold loadInside
  rw [sum_comm]
  have V:T.card=(box E f i).card-1:=card_erase_of_mem (here I f)
  unfold T at B V
  omega

theorem Peak.high (P:Peak E f i):∃d:Option (ZMod 3),5≤crossCount E f i d:=by
  by_contra! L
  have B (d:Option (ZMod 3)):loadInside E f i d+3*crossCount E f i d≤15:=by
    have B:=P.allow d
    have D:=L d
    have V:=load_div E f i d
    omega
  have T:=sum_le_sum (s:=univ) (fun d _=>B d)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,show Fintype.card (Option (ZMod 3))=4 by decide,smul_eq_mul] at T
  have Q:=load_needed (f:=f) P.inside (S:=∅) (empty_subset _) (by simp)
  have:=P.size
  have U:=rooms E f i
  omega

theorem three_other {F:Option (ZMod 3)→ℕ} (d:Option (ZMod 3))
    (Q:∀e,F e≤L):(∑e,F e)≤F d+3*L:=by
  rw [←add_sum_erase _ _ (mem_univ d)]
  have U:=sum_le_sum (s:=univ.erase d) (fun e _=>Q e)
  rw [sum_const,card_erase_of_mem (mem_univ d),card_univ,
    show Fintype.card (Option (ZMod 3))=4 by decide,smul_eq_mul] at U
  exact Nat.add_le_add_left U _

theorem Peak.switch (P:Peak E f i) (J:j∈box E f i):Peak E f j:=by
  refine ⟨P.cap,P.size,(mem_box.mp J).1,?_⟩
  rw [same_box (mem_box.mp J).2]
  exact P.largest

end Plate

end Torus.Compression.Pivot.Majority.Rays.Fan
