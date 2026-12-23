import TorusFiveArborTiltLineTotal
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy

def Bound (m k:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀ t c:ℤ, (pick m (fun y=>t*y+c) f V).card≤k

def Abundant (m k d:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  Bound m k f V ∧ m*k≤V.card+d

theorem bound_sum (hm:0<m) (A:Bound m k f V):V.card≤m*k:=by
  let _:NeZero m:=⟨hm.ne'⟩
  let g:ι→ZMod m:=fun i=>(f i).1
  have E:(∑c:ZMod m,(V.filter fun i=>g i=c).card)=V.card:=by
    rw [sum_card_fiberwise_eq_card_filter V univ g]
    simp
  rw [←E]
  apply le_trans (sum_le_card_nsmul _ _ k ?_)
  · simp [ZMod.card]
  intro c _
  apply le_trans _ (A 0 c.val)
  apply card_le_card
  intro i hi
  simpa only [pick,mem_filter,g,zero_mul,zero_add,←ZMod.intCast_eq_intCast_iff,
    Int.cast_natCast,ZMod.natCast_zmod_val] using hi

theorem deficit {α:Type} [Fintype α] (u v:α→ℕ)
    (L:∀y,u y≤v y) (E:(∑y,v y)≤(∑y,u y)+d) (y:α):v y≤u y+d:=by
  have K:=sum_le_sum (s:=univ.erase y) (f:=u) (g:=v) (fun x _=>L x)
  rw [←add_sum_erase _ v (mem_univ y),←add_sum_erase _ u (mem_univ y)] at E
  omega

theorem full_cell {α:Type} [Fintype α] (u v:α→ℕ)
    (L:∀y,u y≤v y) (E:(∑y,v y)≤(∑y,u y)+d) (D:d<Fintype.card α):∃y,u y=v y:=by
  by_contra! h
  have K:(∑y,(u y+1))≤∑y,v y:=sum_le_sum fun y _=>lt_of_le_of_ne (L y) (h y)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at K
  omega

variable [Fact p.Prime]
local notation "F" => ZMod p

noncomputable def row (f:ι→Point) (V:Finset ι) (y:F):Finset ι:=
  V.filter fun i=>((f i).2:F)=y

theorem rows_sum (f:ι→Point) (V:Finset ι):
    (∑y:F,(row f V y).card)=V.card:=by
  unfold row
  rw [sum_card_fiberwise_eq_card_filter V univ (fun i=>((f i).2:F))]
  simp

theorem row_pick (u:ℤ→ℤ) (y:F):
    row f (pick m u f V) y=pick m u f (row f V y):=by
  ext i
  simp only [pick,row,mem_filter]
  tauto

theorem lock (f:ι→Point) (V:Finset ι) (t:ℤ):
    (∑c:F,(pick p (fun y=>t*y+c.val) f V).card)=V.card:=by
  let u:ι→F:=fun i=>(f i).1-t*(f i).2
  have E (c:F):pick p (fun y=>t*y+c.val) f V=V.filter fun i=>u i=c:=by
    ext i
    simp only [pick,mem_filter,u,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_iff_eq_add']
  simp_rw [E]
  rw [sum_card_fiberwise_eq_card_filter V univ u]
  simp

#print axioms lock

end Energy

end Torus.Projection
