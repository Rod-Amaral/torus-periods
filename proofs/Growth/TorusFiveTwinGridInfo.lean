import TorusFiveTwinGridLast
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable {B:Plate m} {a b c:Cell}
structure Info (B:Plate m) (u v:U) (M:Cell) : Prop where
  count : M.count=B.cnt u v
  split : M.split=true→∃d:U,d.2=1 ∧ B.dbl u v d
  flat : M.split=false→∀i j:Fin m, i∈B.cell u v→j∈B.cell u v→(B.bit i).2=(B.bit j).2

theorem Info.same_bit (h:Info B u v a) (p:a.split=false) (q:¬B.dbl u v Y)
    (hi:i∈B.cell u v) (hj:j∈B.cell u v) : B.bit i=B.bit j:=by
  obtain ⟨x,l⟩:=(B.mem _ _ _).mp hi
  obtain ⟨y,r⟩:=(B.mem _ _ _).mp hj
  have E:=(h.flat p i j hi hj)
  have D:∀a b:U,a.2=b.2→a=b ∨ b=a+Y:=by decide +kernel
  exact (D _ _ E).resolve_right (fun k=>q ⟨i,j,x,y,l,r,k⟩)

theorem Info.twins (h:Info B u v a) (p:a.split=false) (q:¬B.dbl u v Y)
    (n:2≤a.count) : B.twins u v:=by
  rw [h.count] at n
  obtain ⟨i,hi,j,hj,ne⟩:=one_lt_card.mp (show 1<(B.cell u v).card from n)
  obtain ⟨x,l⟩:=(B.mem _ _ _).mp hi
  obtain ⟨y,r⟩:=(B.mem _ _ _).mp hj
  exact ⟨i,j,ne,x,y,l,r,h.same_bit p q hi hj⟩

theorem Info.large (h:Info B u v a) (L:Long B) (s:0<B.n (u+X)) (t:0<B.n (u+Z))
    (p:a.split=false) (q:¬B.dbl u v Y) (n:3≤a.count) : False:=by
  rw [h.count] at n
  obtain ⟨i,hi⟩:=card_pos.mp (show 0<(B.cell u v).card by change 3≤(B.cell u v).card at n;omega)
  obtain ⟨j,hj,k,hk,jk⟩:=one_lt_card.mp
    (show 1<((B.cell u v).erase i).card by rw [card_erase_of_mem hi];change 3≤(B.cell u v).card at n;omega)
  obtain ⟨x,l⟩:=(B.mem _ _ _).mp hi
  have E (w:Fin m) (hw:w ∈ (B.cell u v).erase i) : B.vec i w=ink Y:=by
    obtain ⟨ne,g⟩:=mem_erase.mp hw
    obtain ⟨y,r⟩:=(B.mem _ _ _).mp g
    have d:=B.twin_line L s t (y.trans x.symm) (r.trans l.symm) (h.same_bit p q g hi) x ne.symm
    rw [←show times 1 (B.vec i w)=B.vec i w by ext <;> simp [times]];exact d
  apply jk;apply B.inj
  exact sub_left_inj.mp ((E j hj).trans (E k hk).symm)

#print axioms Info.large

end Torus.Weave
