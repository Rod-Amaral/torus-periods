import TorusFiveForestScore
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

theorem even_totals (a:ℕ) (f:ℕ→F)
    (u:∀ A:F,groupSize p (a+1) f A≤p^a) (A:F) : p^a≤groupSize p (a+1) f A := by
  by_contra! no
  have g := sum_lt_sum (s:=univ) (f:=groupSize p (a+1) f) (g:=fun _:F => p^a)
    (fun i _ => u i) ⟨A,mem_univ _,no⟩
  have e : (∑ A:F,groupSize p (a+1) f A)=p^(a+1) := by
    unfold groupSize
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [e,sum_const,card_univ,ZMod.card,smul_eq_mul,pow_succ'] at g
  exact lt_irrefl _ g

theorem EvenSplit.double (odd:2<p) (E:EvenSplit p a 1 f)
    (v:Tint p (a+1+1) 0 z f) (h:Feasible p (a+1+1) n z) :
    ∃ A:F,p^(a+1)<groupSize p (a+1+1) f A := by
  obtain ⟨i,l,li,e⟩ := h.duplicate odd
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  have same := (v.diff (put_lt i pos) (put_lt l pos)).mpr (by
    simp only [zero_add,pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue h.lip]
    exact e.symm)
  rw [EvenSplit] at E
  let A := f (put i 0)
  have count (j:F) (fix:f (put j 0)=A) : groupSize p (a+1) (f ∘ put j) A=p^(a+1) := by
    have g := E.2 j
    rw [EvenSplit] at g
    obtain ⟨c,solid⟩ := g
    rw [groupSize,filter_true_of_mem (fun x hx =>
      (solid _ (mem_range.mp hx)).trans ((solid 0 pos).symm.trans fix)),card_range]
  refine ⟨A,?_⟩
  rw [group_total,←sum_erase_add _ _ (mem_univ i),count i rfl]
  have g := single_le_sum (f:=fun j:F => groupSize p (a+1) (f ∘ put j) A)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨li,mem_univ l⟩)
  rw [count l same.symm] at g
  omega

theorem EvenSplit.initial (odd:2<p) (E:EvenSplit p a 1 f) (D:Distributed p a s 1 z)
    (h:Feasible p (a+1+1) (2*(a+1)+1+s+1) z)
    (u:Linked p (a+1+1) s z f A) (large:p^(a+1)≤groupSize p (a+1+1) f A) :
    ∃ x,Wins p a s 0 z f A x := by
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le pos large)
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  obtain ⟨i,y,hy,rfl⟩ := breakdown (mem_range.mp hw)
  rw [EvenSplit] at E
  have g := E.2 i
  rw [EvenSplit] at g
  obtain ⟨c,solid⟩ := g
  rw [Distributed] at D
  have C := D i
  rw [Distributed] at C
  obtain ⟨x,hx,⟨d,hd,r,U⟩,base⟩ := C.base odd (h.restrict i)
  have eq : f (put i x)=A := (solid _ hx).trans ((solid _ hy).symm.trans ew)
  refine ⟨put i x,put_lt i hx,eq,⟨d,hd,r,U.branch h⟩,?_⟩
  have b := u.bill (i:=i) h.lip hx eq (a+1)
  have low := Nat.mul_le_mul_left p base
  have size : groupSize p (a+1) (f ∘ put i) A ≤ p^(a+1) :=
    (card_filter_le _ _).trans_eq (card_range _)
  rw [←mul_assoc,mul_comm p (_*(p-1)),mul_assoc,←pow_succ'] at low
  simp only [baseline,zero_mul,add_zero]
  omega

#print axioms EvenSplit.double
#print axioms EvenSplit.initial
end Torus.Pencil
