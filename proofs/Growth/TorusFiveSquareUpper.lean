import TorusFiveSquareNet
import TorusFiveSquareOracle
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

variable (B:Board)

theorem Board.order : ∃u d e f:U,Ax d e f ∧ B.n (u+f) ≤ B.n (u+e) ∧
    B.n (u+e) ≤ B.n (u+d) ∧ B.n (u+d) ≤ B.n u:=by
  obtain ⟨a,ha,ma⟩:=exists_max_image univ B.n univ_nonempty
  have E:(univ.erase a).card=3:=by rw [card_erase_of_mem ha];decide
  obtain ⟨b,hb,mb⟩:=exists_max_image _ B.n (card_pos.mp (by omega:0<(univ.erase a).card))
  have F:((univ.erase a).erase b).card=2:=by rw [card_erase_of_mem hb,E]
  obtain ⟨c,hc,mc⟩:=exists_max_image _ B.n
    (card_pos.mp (by omega:0<((univ.erase a).erase b).card))
  have G:(((univ.erase a).erase b).erase c).card=1:=by rw [card_erase_of_mem hc,F]
  obtain ⟨r,hr⟩:=card_pos.mp (by omega:0<(((univ.erase a).erase b).erase c).card)
  refine ⟨a,b-a,c-a,r-a,?_,?_⟩
  · simp only [mem_erase] at hb hc hr
    simp only [Ax,ne_eq,sub_eq_zero,sub_left_inj]
    exact ⟨hb.1,hc.2.1,hr.2.2.1,hc.1.symm,hr.2.1.symm,hr.1.symm⟩
  simp only [add_sub_cancel]
  exact ⟨mc r (mem_erase.mp hr).2,mb c (mem_erase.mp hc).2,ma b (mem_univ _)⟩

include B in
theorem Board.no15 : False:=by
  obtain ⟨u,d,e,f,h,dc,cb,ba⟩:=B.order
  obtain ⟨p,hp⟩:=B.pick u
  obtain ⟨q,hq⟩:=B.pick (u+d)
  obtain ⟨r,hr⟩:=B.pick (u+e)
  obtain ⟨s,hs⟩:=B.pick (u+f)
  let A:=B.row u p d e f
  let L:=B.row (u+d) q d e f
  let M:=B.row (u+e) r d e f
  let N:=B.row (u+f) s d e f
  have E:sorted A.num L.num M.num N.num:=by
    simp only [A,L,M,N,B.size h]
    exact ⟨dc,cb,ba,B.max8 h hp,B.all h u⟩
  have bad:=absent forbid_all E (B.in_menu h hp) (B.in_menu h hq)
    (B.in_menu h hr) (B.in_menu h hs)
  have x:Links B u d e f L.X M.Y N.Z:=
    ⟨h,B.link h hq,B.linkY h hr,B.linkZ h hs⟩
  have y:Links B (u+d) d e f A.X N.Y M.Z:=
    ⟨h,by rw [back];exact B.link h hp,by rw [h.de];exact B.linkY h hs,
      by rw [h.df];exact B.linkZ h hr⟩
  have z:Links B (u+e) d e f N.X A.Y L.Z:=
    ⟨h,by rw [h.alt.de];exact B.link h hs,by rw [back];exact B.linkY h hp,
      by rw [h.ef];exact B.linkZ h hq⟩
  have w:Links B (u+f) d e f M.X L.Y A.Z:=
    ⟨h,by rw [h.last.de];exact B.link h hr,by rw [h.last.df];exact B.linkY h hq,
      by rw [back];exact B.linkZ h hp⟩
  have good:conserve A L M N=true:=by
    simp only [conserve,Bool.and_eq_true]
    exact ⟨⟨⟨x.pass p,y.pass q⟩,z.pass r⟩,w.pass s⟩
  exact Bool.noConfusion (bad.symm.trans good)

theorem upper16 : tau 16 16 ≤ 14 := by
  by_contra! h
  obtain ⟨f,cap⟩ := tau_spec (by decide : 0<16) (by decide : 0<16)
  let e : I → Fin (tau 16 16) := Fin.castLE h
  have inj : Function.Injective e := fun _ _ he => Fin.ext (congrArg (fun i : Fin (tau 16 16) => i.val) he)
  obtain ⟨T⟩ := from_cap (fun i => f (e i))
    (fun _ _ _ a b c => cap _ _ _ (inj.ne a) (inj.ne b) (inj.ne c))
  exact T.no15

#print axioms upper16

end Torus.Sixteen
