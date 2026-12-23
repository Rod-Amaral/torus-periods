import TorusFiveArborRatioColor
namespace Torus.Near
open Finset ArcGap Tall Ovals
open scoped Classical
variable {m n p q a b k t u v d N r s : ℕ} {I J : Type}

theorem Paint.shrink (H:Paint m n t N) (hm:0<m) (le:u≤t) (many:m*t≤N+d) :
    ∃ B:ℕ, Paint m n u B ∧ m*u≤B+debt t d u := by
  obtain ⟨f,w,F⟩:=H
  let c (x:Fin t):=(univ.filter fun i=>w i=x).card
  have E:(∑ x,c x)=N:=by
    unfold c
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  obtain ⟨A,R,Y⟩:=choose_weight hm le c (by rwa [E])
  let V:=univ.filter fun i=>w i∈A
  have D:(∑ x∈A,c x)=V.card:=sum_card_fiberwise_eq_card_filter _ _ w
  rw [D] at Y
  let e:Fin V.card ≃ ↥V:=(equivFin V).symm
  let g (i:Fin V.card):↥A:=⟨w (e i).val,(mem_filter.mp (e i).property).2⟩
  let a:=equivFinOfCardEq R
  refine ⟨V.card,⟨fun i=>f (e i).val,fun i=>a (g i),?_⟩,Y⟩
  intro i j k ij ik jk L
  have inj:Function.Injective (fun i=>(e i).val):=fun _ _ T=>e.injective (Subtype.ext T)
  obtain ⟨P,Q,W⟩:=F _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk) L
  refine ⟨fun B=>P ?_,fun B=>Q ?_,fun B=>W ?_⟩ <;> exact congrArg Subtype.val (a.injective B)
end Torus.Near
