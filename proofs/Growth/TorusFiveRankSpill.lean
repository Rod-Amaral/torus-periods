import TorusFiveRankSplit
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

noncomputable def layer (k N:ℕ) := (upto N).filter (fun m=>m.primeFactors.card=k)
noncomputable def spoiled (s k N:ℕ) := (layer k N).filter (fun m=>¬ clear s k m)

theorem spill (hy:43+s<scaleTop t) (hs:0<s) (room:1+s*3*(k+2)≤32^u)
    (lo:scaleTop (t+u)≤N) (hi:N≤scaleTop (t+u+1)) :
    32^t*(spoiled s (k+2) N).card ≤
    (2+4*(((2+(43+s))+2*32^(u+1)+2*s)*(rate (t+u+1)+2)^k))*N:=by
  let Y:=scaleTop t
  let P:=Y^s
  let X:=(P^3)^(k+2)
  let A:=upto X
  let B:=(upto N).filter (fun m=>¬ NoSquare P m)
  let C:=placed P N (defects s Y N k)
  have sub:spoiled s (k+2) N⊆A∪B∪C:=by
    intro m h
    obtain ⟨z,ban⟩:=mem_filter.mp h
    obtain ⟨v,card⟩:=mem_filter.mp z
    obtain ⟨pos,lim⟩:=mem_upto.mp v
    by_cases small:m≤X
    · exact mem_union_left _ (mem_union_left _ (mem_upto.mpr ⟨pos,small⟩))
    by_cases sq:NoSquare P m
    · exact mem_union_right _ (separate hy hs pos lim card sq (lt_of_not_ge small) ban)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨v,sq⟩))
  have floor:32^t≤Y:=Nat.lt_two_pow_self.le
  have large:scaleTop t≤P:=Nat.le_pow hs
  have pos:0<Y:=by omega
  have a:32^t*A.card≤N:=by
    rw [show A=upto X from rfl,size_upto]
    apply (Nat.mul_le_mul_right _ floor).trans
    apply le_trans _ lo
    change Y*((Y^s)^3)^(k+2)≤_
    rw [←pow_mul,←pow_mul,←pow_succ']
    rw [show scaleTop (t+u)=Y^(32^u) by unfold Y scaleTop;rw [pow_add,pow_mul]]
    exact Nat.pow_le_pow_right pos (by rw [←mul_assoc s];omega)
  have b:32^t*B.card≤N:=by
    apply (Nat.mul_le_mul_right _ (floor.trans large)).trans
    exact sq_count (pos.trans_le large) (filter_subset _ _) (fun _ z=>(mem_filter.mp z).2)
  have r:N≤Y^(32^(u+1)):=by
    simpa only [Y,scaleTop,add_assoc,pow_add 32 t,←pow_mul] using hi
  have c:=placed_bound large (defects_cost (show 1<Y by omega) r hi s k) N
  have cap:32^t*(spoiled s (k+2) N).card ≤ 32^t*A.card+32^t*B.card+32^t*C.card:=by
    rw [←mul_add,←mul_add]
    exact Nat.mul_le_mul_left _ ((card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
  apply cap.trans
  rw [add_mul 2 _ N,two_mul]
  exact Nat.add_le_add (Nat.add_le_add a b) c

#print axioms spill

end Torus.Distribution.Rank
