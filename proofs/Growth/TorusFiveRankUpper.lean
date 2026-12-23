import TorusFiveRankLower
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem capture (w:m∈layer (k+2) N) (g:clear (k+2) (k+2) m)
    (big:Y^2<m) : m∈placed Y N (packs N (k+1)):=by
  obtain ⟨inc,card⟩:=mem_filter.mp w
  obtain ⟨_,lim⟩:=mem_upto.mp inc
  obtain ⟨S,sz,g,e⟩:=g
  have pf:m.primeFactors=S:=by rw [e,g.primes]
  have ne:S.Nonempty:=card_pos.mp (by omega)
  let p:=S.max' ne
  have z:p∈S:=max'_mem _ _
  have most:∀q∈S,q≤p:=fun _ v=>le_max' _ _ v
  let T:=S.erase p
  let r:=∏q∈T,q
  have rep:m=r*p:=by
    rw [e,mul_comm r p]
    exact (mul_prod_erase S (fun x=>x) z).symm
  have ht:T.card=k+1:=by unfold T;rw [card_erase_of_mem z];omega
  have h:apart (k+2) T:=g.sub (erase_subset _ _)
  have size:0<r:=h.pos
  have gap:r<p:=by
    have d:r^1<p:=g.room z most (by change T.card*1≤k+2;omega)
    simpa using d
  have large:Y<p:=by
    by_contra! fail
    have a:=Nat.mul_le_mul (gap.le.trans fail) fail
    rw [rep,sq] at big
    exact big.not_ge a
  have inpack:r∈packs N (k+1):=by
    rw [←ht]
    apply prod_mem
    intro q v
    have zk:q∈m.primeFactors:=by rw [pf];exact mem_of_mem_erase v
    exact mem_union_left _ (up_iff.mpr ⟨(h.1 _ v).1,
      (Nat.le_of_dvd (mem_upto.mp inc).1 (Nat.mem_primeFactors.mp zk).2.1).trans lim⟩)
  have cut:p≤N/r:=(Nat.le_div_iff_mul_le size).mpr ((mul_comm p r).le.trans (rep.ge.trans lim))
  rw [rep]
  exact mem_across (f:=fun a=>band Y (N/a)) inpack
    (mem_filter.mpr ⟨up_iff.mpr ⟨(g.1 _ z).1,cut⟩,large⟩)

def upperCost (k:ℕ) := 2*(1+4*200^(k+1))

theorem layer_upper (hu:0<u) (ht:u<t) (lo:scaleTop (t+u)≤N) (hi:N≤scaleTop (t+u+1))
    (few:2*(spoiled (k+2) (k+2) N).card≤(layer (k+2) N).card) :
    32^t*(layer (k+2) N).card ≤ upperCost k*t^(k+1)*N:=by
  let Y:=scaleTop t
  let A:=upto (Y^2)
  let B:=placed Y N (packs N (k+1))
  have sub:layer (k+2) N⊆spoiled (k+2) (k+2) N ∪ (A∪B):=by
    intro m h
    by_cases clear:clear (k+2) (k+2) m
    · by_cases big:Y^2<m
      · exact mem_union_right _ (mem_union_right _ (capture h clear big))
      exact mem_union_right _ (mem_union_left _
        (mem_upto.mpr ⟨(mem_upto.mp (mem_filter.mp h).1).1,le_of_not_gt big⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨h,clear⟩)
  have dom:=(card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have result:(layer (k+2) N).card≤2*(A.card+B.card):=by omega
  have a:32^t*A.card≤N:=by
    rw [show A=upto _ from rfl,size_upto]
    apply (Nat.mul_le_mul_right _ (show 32^t≤Y from Nat.lt_two_pow_self.le)).trans
    rw [←pow_succ']
    apply le_trans _ lo
    rw [show scaleTop (t+u)=Y^(32^u) by unfold Y scaleTop;rw [pow_add,pow_mul]]
    exact Nat.pow_le_pow_right (by unfold Y scaleTop;positivity)
      ((by decide:3≤32).trans (Nat.le_pow hu))
  have scale:rate (t+u+1)+2≤200*t:=by unfold rate;omega
  have b:32^t*B.card≤4*((200*t)^(k+1))*N:=
    (placed_bound (le_refl Y) (packs_cost hi (k+1)) N).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)))
  have f:N≤t^(k+1)*N:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega:0<t))
  apply (Nat.mul_le_mul_left _ result).trans
  rw [mul_left_comm,mul_add (32^t)]
  apply (Nat.mul_le_mul_left 2 (Nat.add_le_add (a.trans f) b)).trans
  unfold upperCost
  rw [mul_pow]
  exact le_of_eq (by ring)

#print axioms layer_upper

end Torus.Distribution.Rank
