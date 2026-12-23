import TorusFiveArborTritLine
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

theorem enough (U:Finset I) (w:I→Fin t): 2*(rich U w 2).card≤(heavy U w).card:=by
  have K:=sum_le_sum (s:=rich U w 2) (f:=fun _=>2) (g:=fun z=>(fibre U w z).card)
    (fun z hz=>mem_rich.mp hz)
  unfold fibre at K
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_card_fiberwise_eq_card_filter] at K
  exact K

theorem lone (W:Finset I) (g:I→F) (A:8≤W.card) (B:∀d,(part W g d).card≤3)
    {r s:F} (R:(part W g r).card≤2) (S:(part W g s).card≤2):r=s:=by
  by_contra D
  let c:=fun d=>(part W g d).card
  have T:=sum_le_card_nsmul ((univ.erase r).erase s) c 3 (fun d _=>B d)
  have E:s∈univ.erase r:=mem_erase.mpr ⟨Ne.symm D,mem_univ _⟩
  rw [card_erase_of_mem E,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at T
  have U₁:=add_sum_erase (univ.erase r) c E
  have U₂:=add_sum_erase univ c (mem_univ r)
  have U₃:(∑ d,c d)=W.card:=Average.total _ _
  change c r≤2 at R
  change c s≤2 at S
  have K : (∑ x∈(univ.erase r).erase s,c x)≤3:=T
  omega

theorem Board.used (h:Board 0 U f w) (A:i∈fibre U w z) (B:j∈fibre U w z)
    (ij:i≠j) (E:level f c i=level f c j) :
    (part (heavy U w) (level f c) (level f c i)).card≤2:=by
  have D:part (heavy U w) (level f c) (level f c i)⊆{i,j}:=by
    intro k K
    obtain ⟨T,P⟩:=mem_part.mp K
    by_contra H
    simp at H
    exact h.safe i (mem_fibre.mp A).1 j (mem_fibre.mp B).1 k (mem_filter.mp T).1 ij (Ne.symm H.1) (Ne.symm H.2)
      ((mem_fibre.mp A).2.trans (mem_fibre.mp B).2.symm) (across E P.symm)
  exact (card_le_card D).trans (by simp [ij])

theorem Board.leaf_pairs (h:Board 0 U f w) : (rich U w 2).card≤3:=by
  by_contra! L
  have big:8≤(heavy U w).card:=by have:=enough U w;omega
  let T:=rich U w 2
  have H (z:↥T):∃c:F,∃i∈fibre U w z.val,∃j∈fibre U w z.val,i≠j ∧ level f c i=level f c j:=by
    obtain ⟨i,A,j,B,D⟩:=two_points z.property
    obtain ⟨c,E⟩:=h.meet A B D
    exact ⟨c,i,A,j,B,D,E⟩
  choose v W using H
  have K:Function.Injective v:=by
    intro x y g
    obtain ⟨i,A,j,B,D,E⟩:=W x
    obtain ⟨l,M,k,N,P,Q⟩:=W y
    rw [←g] at Q
    have same:=lone _ _ big (h.line_le (v x)) (h.used A B D E) (h.used M N P Q)
    by_contra neq
    have X:i≠l:=by rintro rfl;exact neq (Subtype.ext ((mem_fibre.mp A).2.symm.trans (mem_fibre.mp M).2))
    have Y:j≠l:=by rintro rfl;exact neq (Subtype.ext ((mem_fibre.mp B).2.symm.trans (mem_fibre.mp M).2))
    exact h.safe i (mem_fibre.mp A).1 j (mem_fibre.mp B).1 l (mem_fibre.mp M).1 D X Y
      ((mem_fibre.mp A).2.trans (mem_fibre.mp B).2.symm) (across E same)
  have := Fintype.card_le_of_injective v K
  rw [Fintype.card_coe,ZMod.card] at this
  exact L.not_ge this
end Torus.Near.Trit
