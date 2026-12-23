import TorusFiveArborTiltPeriod
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

variable [Fintype ι]

theorem exactFibers [NeZero m] {g:ι→ZMod m} (N:Fintype.card ι=m*k)
    (bound:∀c:ZMod m,(univ.filter fun i=>g i=c).card≤k):
    ∀c:ZMod m,(univ.filter fun i=>g i=c).card=k:=by
  have E:(∑c:ZMod m,(univ.filter fun i=>g i=c).card)=∑_c:ZMod m,k:=by
    rw [sum_card_fiberwise_eq_card_filter univ univ g]
    simp [N,ZMod.card]
  exact fun c=>(sum_eq_sum_iff_of_le (fun u _=>bound u)).mp E c (mem_univ c)

theorem exactSum [NeZero m] {g:ι→ZMod m}
    (exact:∀c:ZMod m,(univ.filter fun i=>g i=c).card=k):
    ∑i,g i=(k:ZMod m)*∑c:ZMod m,c:=by
  rw [←sum_fiberwise univ g,mul_sum]
  apply sum_congr rfl
  intro c _
  have E:(∑i∈univ.filter (fun i=>g i=c),g i)=
      ∑_i∈univ.filter (fun i=>g i=c),c:=
    sum_congr rfl (fun _ h=>(mem_filter.mp h).2)
  rw [E,sum_const,exact c,nsmul_eq_mul]

theorem optionCount {α:Type} [DecidableEq α] (g:Option ι→α) (c:α):
    (univ.filter fun i=>g i=c).card=
      (univ.filter fun i=>g (some i)=c).card+if g none=c then 1 else 0:=by
  rw [card_filter,card_filter,Fintype.sum_option,add_comm]

theorem fillCount [NeZero m] {g:Option ι→ZMod m} (N:Fintype.card ι+1=m*k)
    (bound:∀c:ZMod m,(univ.filter fun i=>g (some i)=c).card≤k)
    (T:∑i,g i=(k:ZMod m)*∑c:ZMod m,c):
    ∀c:ZMod m,(univ.filter fun i=>g i=c).card=k:=by
  obtain ⟨c,hc⟩:∃c:ZMod m,(univ.filter fun i=>g (some i)=c).card<k:=by
    by_contra! h
    have H:=sum_card_fiberwise_eq_card_filter univ (univ:Finset (ZMod m)) (fun i=>g (some i))
    have L: (∑_c:ZMod m,k)≤∑c:ZMod m,(univ.filter fun i=>g (some i)=c).card:=
      sum_le_sum (fun c _=>h c)
    rw [H] at L
    simp [ZMod.card] at L
    omega
  let G:Option ι→ZMod m:=fun x=>x.elim c (fun i=>g (some i))
  have U:∀u:ZMod m,(univ.filter fun i=>G i=u).card=k:=by
    apply exactFibers (by simpa using N)
    intro u
    rw [optionCount]
    change (univ.filter fun i=>g (some i)=u).card+(if c=u then 1 else 0)≤k
    by_cases q:c=u
    · subst u;rw [ite_eq_left rfl];omega
    rw [ite_eq_right q,add_zero]
    exact bound u
  have V:=T.trans (exactSum U).symm
  rw [Fintype.sum_option,Fintype.sum_option] at V
  have W:g none=G none:=add_right_cancel V
  intro u
  rw [optionCount,W]
  specialize U u
  rw [optionCount] at U
  exact U

#print axioms fillCount

end Torus.Projection
