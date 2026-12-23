import TorusFiveArborTiltPrimitive
import TorusFiveArborTiltAbsent
namespace Torus.Pencil.Rows
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

/-- Slopes are written as change of column divided by change of height. -/
def ray (f g:ι→ZMod p) (i j:ι):ZMod p:=(g i-g j)/(f i-f j)

structure Plot (f g:ι→ZMod p):Prop where
  size:Fintype.card ι=p+2
  rows:3≤(univ.image f).card
  unique:∀i j,f i=f j → g i=g j → i=j
  distinct:∀i,Set.InjOn (ray f g i) ↑(rest f (f i))

variable {f g:ι→ZMod p}

open scoped Classical

theorem Plot.small (H:Plot f g) (y:ZMod p):mult f y<p:=by
  have E:1<((univ.image f).erase y).card:=by
    have:=H.rows
    by_cases h:y∈univ.image f
    · rw [card_erase_of_mem h];omega
    rw [erase_eq_of_notMem h];omega
  obtain ⟨u,hu,v,hv,uv⟩:=one_lt_card.mp E
  obtain ⟨uy,m⟩:=mem_erase.mp hu
  obtain ⟨vy,n⟩:=mem_erase.mp hv
  obtain ⟨i,_,rfl⟩:=mem_image.mp m
  obtain ⟨j,_,rfl⟩:=mem_image.mp n
  have S:insert j (fiber f y)⊆rest f (f i):=by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hk with rfl|b
    · exact uv.symm
    rw [(mem_filter.mp b).2]
    exact uy.symm
  have C:=card_le_univ ((rest f (f i)).image (ray f g i))
  rw [card_image_of_injOn (H.distinct i)] at C
  have X:=(card_le_card S).trans C
  rw [card_insert_of_notMem (by simp [fiber,vy]),ZMod.card] at X
  exact X

theorem Plot.residue (H:Plot f g) (y:ZMod p) (hy:y∈univ.image f):
    h (rest f y) (fun i=>(y-f i)⁻¹) (mult f y-1)=0:=by
  let s:=rest f y
  let a (i:ι):=(y-f i)⁻¹
  let b (i:ι):= -a i*g i
  let n:=mult f y-1
  have sp:=H.small y
  have fp:=mult_pos f hy
  have hn:n<p-1:=by unfold n;omega
  obtain ⟨P,hP,cP,eP⟩:=homogeneous s a b n (by omega)
  have roots (i:ι) (hi:i∈fiber f y):eval (g i) P=0:=by
    have eq: f i=y:=(mem_filter.mp hi).2
    have E:s=rest f (f i):=by rw [eq]
    have L:(fun j=>a j*g i+b j)=ray f g i:=by
      funext j
      simp only [a,b,ray,eq,div_eq_mul_inv]
      ring
    have size:n+s.card=p+1:=by
      have:=H.size
      have J:mult f y+s.card=Fintype.card ι:=cards f y
      unfold n
      omega
    rw [eP,L]
    exact absent s _ (by rw [E];exact H.distinct i) size hn
  have inj:Function.Injective (fun i:↥(fiber f y)=>g i):=by
    intro i j e
    apply Subtype.ext
    exact H.unique _ _ ((mem_filter.mp i.2).2.trans (mem_filter.mp j.2).2.symm) e
  have zero:=P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj
    (fun i=>roots i i.property) (by rw [Fintype.card_coe]; unfold n at hP;unfold mult at fp hP;omega)
  rw [zero,coeff_zero] at cP
  exact cP.symm

theorem Plot.impossible (H:Plot f g):False:=by
  have E (y):∃A B,y∈univ.image f → Piece f y A B:=by
    by_cases hy:y∈univ.image f
    · obtain ⟨A,B,W⟩:=piece f y (H.small y).le (H.residue y hy)
      exact ⟨A,B,fun _=>W⟩
    exact ⟨0,0,fun h=>(hy h).elim⟩
  choose A B G using E
  exact assemble H.size H.rows A B G

#print axioms Plot.impossible

end
end Torus.Pencil.Rows
