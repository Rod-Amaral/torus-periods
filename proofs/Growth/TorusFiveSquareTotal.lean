import TorusFiveSquareRoom
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

theorem minimum : ∀x:V, 1 + (if times 8 x=0 then 1 else 0)+
    2*(if times 4 x=0 then 1 else 0)+4*(if times 2 x=0 then 1 else 0)≤(slots x).card:=
  by decide +kernel

variable (B:Board)
theorem Board.level0 (i j:I) : times 8 (B.vec i j)=0 ↔ B.top j=B.top i:=by
  rw [first]
  exact ((ink_eq _ 0).trans sub_eq_zero)

theorem Board.level1 (i j:I) :
    times 4 (B.vec i j)=0 ↔ B.top j=B.top i ∧ B.mark j=B.mark i:=by
  constructor
  · intro E
    have X:Lead 4 (B.vec i j) 0:=E
    have Y:=(B.level0 i j).mp X.even
    exact ⟨Y,sub_eq_zero.mp ((second X.even).unique X)⟩
  rintro ⟨h,g⟩
  exact B.snd h (show B.mark j=B.mark i+0 by simpa using g)

theorem count_without (S:Finset I) (i:I) (h:i ∈ S) :
    ((univ.erase i).filter (· ∈ S)).card+1=S.card:=by
  rw [show (univ.erase i).filter (· ∈ S)=S.erase i by ext;simp,card_erase_add_one h]

theorem Board.global (i:I) :
    B.n (B.top i)+2*B.cnt (B.top i) (B.mark i)+
    4*((univ.erase i).filter (fun j=>times 2 (B.vec i j)=0)).card ≤ 13:=by
  have E:=B.budget i (univ.erase i) (notMem_erase i _) univ
  simp only [inter_univ,show (univ : Finset D).card=24 by decide] at E
  have S:=(sum_le_sum (s:=univ.erase i) (fun j _=>minimum (B.vec i j))).trans E
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    ←card_filter,←card_filter,←card_filter,sum_const,smul_eq_mul,mul_one,
    show (univ.erase i).card=14 by simp [I]] at S
  have A:=count_without (B.suit (B.top i)) i (by simp [suit])
  have X:=count_without (B.cell (B.top i) (B.mark i)) i (by simp [cell,suit])
  simp only [B.level0,B.level1] at S
  unfold n cnt
  simp only [cell,suit,mem_filter,mem_univ,true_and] at A X ⊢
  omega

theorem Board.total (i:I) : B.n (B.top i)+2*B.cnt (B.top i) (B.mark i)≤13:=by
  have E:=B.global i;omega

def Board.gap (f g:U) := B.n f+2*B.cnt f g≤9 ∧
  ∃d:U,d≠0 ∧ B.n (f+d)=0 ∧ B.cnt f (g+d)=0

theorem Board.need_gap (h:B.top j=B.top i) (g:B.mark j=B.mark i) (t:B.bit j=B.bit i)
    (ij:i≠j) : B.gap (B.top i) (B.mark i):=by
  have z:=B.trd h g (show B.bit j=B.bit i+0 by simpa using t)
  have R:=B.global i
  have P:0<((univ.erase i).filter (fun j=>times 2 (B.vec i j)=0)).card:=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ij.symm,mem_univ _⟩,z⟩⟩
  exact ⟨by omega,B.hole h g t ij⟩

#print axioms Board.total

end Torus.Sixteen
