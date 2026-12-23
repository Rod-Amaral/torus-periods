import TorusFiveTwinGridPlate
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable (B:Plate m)


theorem Plate.room (i:Fin m) (hd:d≠0) (ok:B.useDir d) (j:Fin m) (p:B.top j=B.top i)
    (q:B.mark j=B.mark i) (r:ℕ) (g:i≠j ∨ r=0) (sz:r ≤ score (B.vec i j) d) :
    B.n (B.top i+d) + 2*B.cnt (B.top i) (B.mark i+d) + r ≤ B.bound d:=by
  let S:Finset (Fin m):=univ.erase i
  have E:=B.allocation i d hd ok
  let A:=B.suit (B.top i+d)
  let C:=B.cell (B.top i) (B.mark i+d)
  have ah:A ⊆ S:=by
    intro k hk
    exact mem_erase.mpr ⟨(B.ne (B.prim (mem_filter.mp hk).2) hd).symm,mem_univ _⟩
  have ch:C ⊆ S:=by
    intro k hk
    obtain ⟨hk,he⟩:=mem_filter.mp hk
    exact mem_erase.mpr ⟨(B.ne (B.snd (mem_filter.mp hk).2 he) hd).symm,mem_univ _⟩
  have lo (k:Fin m) :
      (if k ∈ A then 1 else 0) + 2*(if k ∈ C then 1 else 0) +
      (if k=j then r else 0) ≤ score (B.vec i k) d:=by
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
  have step: ∑ k ∈ S, (if k=j then r else 0)=r:=by
    rw [sum_ite_eq']
    rcases g with h|h
    · exact ite_eq_left (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
    simp [h]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←card_filter,←card_filter,step,
    show S.filter (· ∈ A)=A by ext k;simp only [mem_filter,and_iff_right_of_imp (fun h=>ah h)],
    show S.filter (· ∈ C)=C by ext k;simp only [mem_filter,and_iff_right_of_imp (fun h=>ch h)]] at s
  exact s

theorem Plate.light (i:Fin m) (hd:d≠0) (ok:B.useDir d) :
    B.n (B.top i+d) + 2*B.cnt (B.top i) (B.mark i+d) ≤ B.bound d:=
  B.room i hd ok i rfl rfl 0 (.inr rfl) (Nat.zero_le _)

theorem Plate.tight (h:B.top j=B.top i) (g:B.mark j=B.mark i) (t:B.bit j=B.bit i+d)
    (hd:d≠0) (ok:B.useDir d) :
    B.n (B.top i+d) + 2*B.cnt (B.top i) (B.mark i+d) + 4 ≤ B.bound d:=
  B.room i hd ok j h g _ (.inl (B.ne (B.trd h g t) hd)) (score4 (B.trd h g t) hd)


#print axioms Plate.tight

end Torus.Weave
