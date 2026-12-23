import TorusFiveSquareScore
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

variable (B:Board)

theorem Board.room (i:I) (hd:d≠0) (j:I) (p:B.top j=B.top i)
    (q:B.mark j=B.mark i) (m:ℕ) (g:i≠j ∨ m=0) (sz:m ≤ score (B.vec i j) d) :
    B.n (B.top i+d) + 2*B.cnt (B.top i) (B.mark i+d) + m ≤ 8:=by
  let S:Finset I:=univ.erase i
  have E:=(B.budget i S (notMem_erase i _) (block d)).trans (blocks d)
  let A:=B.suit (B.top i+d)
  let C:=B.cell (B.top i) (B.mark i+d)
  have ah:A ⊆ S:=by
    intro k hk
    exact mem_erase.mpr ⟨(B.ne (B.prim (mem_filter.mp hk).2) hd).symm,mem_univ _⟩
  have ch:C ⊆ S:=by
    intro k hk
    obtain ⟨hk,he⟩:=mem_filter.mp hk
    exact mem_erase.mpr ⟨(B.ne (B.snd (mem_filter.mp hk).2 he) hd).symm,mem_univ _⟩
  have lo (k:I) :
      (if k ∈ A then 1 else 0) + 2*(if k ∈ C then 1 else 0) +
      (if k=j then m else 0) ≤ score (B.vec i k) d:=by
    by_cases kj:k=j
    · subst k
      have ha:j ∉ A:=fun h=>cd hd _ ((mem_filter.mp h).2.symm.trans p)
      have hc:j ∉ C:=fun h=>cd hd _ ((mem_filter.mp h).2.symm.trans q)
      simpa only [ite_eq_right ha,ite_eq_right hc,ite_true,mul_zero,add_zero,zero_add] using sz
    rw [ite_eq_right kj,add_zero]
    by_cases hc:k ∈ C
    · obtain ⟨hx,he⟩:=mem_filter.mp hc
      have ht: B.top k=B.top i:=(mem_filter.mp hx).2
      have ha:k ∉ A:=fun h=>cd hd _ ((mem_filter.mp h).2.symm.trans ht)
      rw [ite_eq_right ha,ite_eq_left hc,zero_add,mul_one]
      exact score2 (B.snd ht he) hd
    rw [ite_eq_right hc,mul_zero,add_zero]
    split
    · rename_i h;exact score1 (B.prim (mem_filter.mp h).2) hd
    exact Nat.zero_le _
  have s:=(sum_le_sum (s:=S) (fun k _=>lo k)).trans E
  have step: ∑ k ∈ S, (if k=j then m else 0)=m:=by
    rw [sum_ite_eq']
    rcases g with h|h
    · exact ite_eq_left (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
    simp [h]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←card_filter,←card_filter,step,
    show S.filter (· ∈ A)=A by ext k;simp only [mem_filter,and_iff_right_of_imp (fun h=>ah h)],
    show S.filter (· ∈ C)=C by ext k;simp only [mem_filter,and_iff_right_of_imp (fun h=>ch h)]] at s
  exact s

theorem Board.light (i:I) (hd:d≠0) :
    B.n (B.top i+d) + 2*B.cnt (B.top i) (B.mark i+d) ≤ 8:=
  B.room i hd i rfl rfl 0 (.inr rfl) (Nat.zero_le _)

theorem Board.tight (h:B.top j=B.top i) (g:B.mark j=B.mark i) (t:B.bit j=B.bit i+d)
    (hd:d≠0) :
    B.n (B.top i+d) + 2*B.cnt (B.top i) (B.mark i+d) + 4 ≤ 8:=
  B.room i hd j h g _ (.inl (B.ne (B.trd h g t) hd)) (score4 (B.trd h g t) hd)

theorem Board.hole (h:B.top j=B.top i) (g:B.mark j=B.mark i) (t:B.bit j=B.bit i)
    (ij:i≠j) : ∃d:U,d≠0 ∧ B.n (B.top i+d)=0 ∧ B.cnt (B.top i) (B.mark i+d)=0:=by
  have z:=fourth (B.trd h g (show B.bit j=B.bit i+0 by simpa using t))
  generalize digit 8 (B.z j)-digit 8 (B.z i)=d at z
  have nd:d≠0:=by
    rintro rfl;exact ij (B.injective (sub_eq_zero.mp (score_zero z)).symm)
  have E:=B.room i nd j h g 8 (.inl ij) (score8 z nd)
  exact ⟨d,nd,by omega,by omega⟩

#print axioms Board.hole

end Torus.Sixteen
