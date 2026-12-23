import TorusFiveRankGap
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem apart.arrange (h:apart s S) (len:2*S.card≤s) :
    ∃l:List ℕ, Stack.Ordered l ∧ Stack.Spaced 1 l ∧ (∀p∈l,p∈S) ∧ l.prod=∏p∈S,p:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with nil|ne
    · exact ⟨[],trivial,trivial,by simp,by simp [nil]⟩
    let p:=S.max' ne
    have mem:p∈S:=max'_mem _ _
    have most:∀q∈S,q≤p:=fun _ v=>le_max' _ _ v
    have lt:=erase_ssubset mem
    have smaller:=card_lt_card lt
    have sub:=h.sub (erase_subset p S)
    obtain ⟨l,ord,space,inside,prod⟩:=ih _ lt sub (by omega)
    have pd:2*l.prod≤p:=by
      rw [prod]
      rcases (S.erase p).eq_empty_or_nonempty with e|e
      · rw [e,prod_empty,mul_one];exact (h.1 _ mem).1.two_le
      have big:=sub.big e
      have r:=h.room (D:=2) mem most (by omega)
      exact le_trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega)) r.le
    refine ⟨p::l,⟨(h.1 _ mem).1,(by have:= (h.1 _ mem).2;omega),?_,ord⟩,
      ⟨space,by rw [one_mul];exact pd⟩,?_,?_⟩
    · intro q v
      obtain ⟨neq,inc⟩:=mem_erase.mp (inside _ v)
      exact lt_of_le_of_ne (most _ inc) neq
    · intro q v
      rcases List.mem_cons.mp v with rfl|z
      · exact mem
      exact mem_of_mem_erase (inside _ z)
    rw [List.prod_cons,prod,mul_prod_erase S (fun x=>x) mem]

theorem clear.full (h:clear s k m) (len:2*k≤s) (hm:1<m) :
    firstFull m=m^2 ∧ ∀n:ℕ,0<n → (HasSet m n (2*m) ↔ m^2∣n):=by
  obtain ⟨S,sz,g,rfl⟩:=h
  obtain ⟨l,o,a,_,e⟩:=g.arrange (by omega)
  have w:Stack.width 0 l=∏p∈S,p:=by simp [Stack.width,e]
  have v:Stack.level 0 l=(∏p∈S,p)^2:=by simp [Stack.level,e]
  have b:1<Stack.width 0 l:=hm.trans_le w.ge
  have sp:Stack.Spaced (2^0) l:=a
  refine ⟨?_,fun n hn=>?_⟩
  · simpa only [w,v] using (Stack.minimum o b).mpr sp
  simpa only [w,v] using Stack.all_heights o b sp hn

#print axioms clear.full

end Torus.Distribution.Rank
