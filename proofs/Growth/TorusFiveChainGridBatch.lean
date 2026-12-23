import TorusFiveChainGridHeld
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

def Board.Records (B:Board) (m:ℕ) (r t:ℤ) : Prop :=
  ∀i:I23, m.testBit (B.key i)=true ↔ i∈B.part r t

set_option maxHeartbeats 15000000 in
theorem Board.records (B:Board) :
    B.Records act0 0 0 ∧ B.Records act1 0 2 ∧ B.Records act2 1 0 ∧ B.Records act3 1 2:=by
  have E:∀ x:Fin 16,∀ y:Fin 64,
    (act0.testBit (ix x y)=true↔x.val%2=0 ∧ y.val%4=0) ∧
    (act1.testBit (ix x y)=true↔x.val%2=0 ∧ y.val%4=2) ∧
    (act2.testBit (ix x y)=true↔x.val%2=1 ∧ y.val%4=0) ∧
    (act3.testBit (ix x y)=true↔x.val%2=1 ∧ y.val%4=2):=by decide +kernel
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;>
    obtain ⟨x,y,hx,hy,e,h,q⟩:=coords (B.pt i) <;>
    have F:=E ⟨x,hx⟩ ⟨y,hy⟩ <;>
    dsimp only at F <;>
    rw [Board.key,e,B.part_mem] <;> unfold Board.y Board.x <;>
    simp only [F.1,F.2.1,F.2.2.1,F.2.2.2] <;> omega

variable {B:Board} {r t d:ℤ} {small:Bool} {m p:ℕ} {l:List I23} {xs:List (ℕ×ℕ)}

theorem Agenda.block {w:Finset I23} (tail:Agenda B small d xs l) (recog:∀i,m.testBit (B.key i)=true ↔ i∈w)
    (ready:∀i∈w,B.Live small d i ∧ B.Go i p)
    (miss:∀i∈l,i∉w) (n:ℕ) (u:Finset I23) (sub:u⊆w) (size:n≤u.card) :
    ∃v,Agenda B small d (List.replicate n (m,p)++xs) v ∧ ∀j∈v,j∈u ∨ j∈l:=by
  induction n generalizing u with
  | zero => exact ⟨l,tail,fun _ e=>.inr e⟩
  | succ n ih =>
    obtain ⟨i,hi,top⟩:=Finset.exists_max_image u B.key (card_pos.mp (by omega))
    obtain ⟨live,g⟩:=ready i (sub hi)
    have h:n≤(u.erase i).card:=by rw [card_erase_of_mem hi];omega
    obtain ⟨v,a,b⟩:=ih (u.erase i) (Subset.trans (erase_subset _ _) sub) h
    have away:i∉v:=by
      intro q
      rcases b i q with q|q
      · exact (mem_erase.mp q).1 rfl
      exact miss i q (sub hi)
    have ordered:∀j∈v,m.testBit (B.key j)=false ∨ B.key j<B.key i:=by
      intro j hj
      rcases b j hj with k|k
      · obtain ⟨ne,t⟩:=mem_erase.mp k
        exact .inr ((top j t).lt_of_ne (fun e=>ne (B.separate live.1 e.symm).symm))
      left;by_contra z;simp only [Bool.not_eq_false] at z
      exact miss j k ((recog j).mp z)
    have odd:∀j∈B.band 1,m.testBit (B.key j)=false:=by
      intro j hj
      by_contra z;simp only [Bool.not_eq_false] at z
      have u:=(ready _ ((recog j).mp z)).1.1
      rw [B.band_mem] at hj
      omega
    rw [List.replicate_succ,List.cons_append]
    refine ⟨i::v,.cons live g ((recog i).mpr (sub hi)) away ordered odd a,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|e
    · exact .inl hi
    exact (b _ e).imp_left fun w=>(mem_erase.mp w).2

theorem Agenda.batch (tail:Agenda B small d xs l) (recog:B.Records m r t)
    (ready:∀i∈B.part r t,B.Live small d i ∧ B.Go i p)
    (miss:∀i∈l,i∉B.part r t) (n:ℕ) (u:Finset I23) (sub:u⊆B.part r t) (size:n≤u.card) :
    ∃v,Agenda B small d (List.replicate n (m,p)++xs) v ∧ ∀j∈v,j∈u ∨ j∈l:=by
  exact tail.block recog ready miss n u sub size

#print axioms Agenda.block
end

end Torus.Chain
