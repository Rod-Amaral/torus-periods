import TorusFiveSquareMenu
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

abbrev Ax (d e f:U) := d≠0 ∧ e≠0 ∧ f≠0 ∧ d≠e ∧ d≠f ∧ e≠f
variable {u v w:U}

theorem Ax.alt (h:Ax d e f) : Ax e d f:=
  ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
theorem Ax.last (h:Ax d e f) : Ax f d e:=
  ⟨h.2.2.1,h.1,h.2.1,h.2.2.2.2.1.symm,h.2.2.2.2.2.symm,h.2.2.2.1⟩

theorem Ax.some (h:Ax d e f) (ne:u≠0) : u=d ∨ u=e ∨ u=f:=
  (by decide +kernel:∀d e f u:U,Ax d e f→u≠0→u=d ∨ u=e ∨ u=f) _ _ _ _ h ne

theorem Ax.de (h:Ax d e f) (u:U) : u+d+e=u+f:=
  (by decide +kernel:∀d e f u:U,Ax d e f→u+d+e=u+f) _ _ _ _ h
theorem Ax.df (h:Ax d e f) (u:U) : u+d+f=u+e:=by rw [add_right_comm,h.last.de]
theorem Ax.ef (h:Ax d e f) (u:U) : u+e+f=u+d:= (by decide +kernel:∀d e f u:U,Ax d e f→u+e+f=u+d) _ _ _ _ h
theorem back (a b:U) : a+b+b=a:=by rw [add_assoc,plus,add_zero]

theorem Ax.any (h:Ax d e f) (u v:U) : v=u ∨ v=u+d ∨ v=u+e ∨ v=u+f:=
  (by decide +kernel:∀d e f u v:U,Ax d e f→v=u ∨ v=u+d ∨ v=u+e ∨ v=u+f) _ _ _ _ _ h

theorem Ax.sum (h:Ax d e f) (u:U) (F:U→ℕ) :
    F u + F (u+d) + F (u+e) + F (u+f)=∑x,F x:=by
  have E:(univ:Finset U)={u,u+d,u+e,u+f}:=by ext v;simp [h.any u v]
  obtain ⟨l,m,r,x,y,z⟩:=h
  rw [E,sum_insert (by simp [l,m,r]),sum_insert (by simp [x,y]),sum_insert (by simp [z]),
    sum_singleton]
  omega

variable (B:Board)
def Board.row (u v d e f:U) : Row :=
  ⟨B.cnt u v,B.cnt u (v+d),B.cnt u (v+e),B.cnt u (v+f)⟩
def Board.best (u v:U) := ∀ w:U, B.cnt u w ≤ B.cnt u v
theorem Board.pick (u:U) : ∃v:U,B.best u v:=by
  obtain ⟨v,_,hv⟩:=exists_max_image univ (B.cnt u) univ_nonempty
  exact ⟨v,fun w=>hv w (mem_univ _)⟩

theorem Board.size (h:Ax d e f) (u v:U) : (B.row u v d e f).num=B.n u:=
  (h.sum v (B.cnt u)).trans
    (card_eq_sum_card_fiberwise (s:=B.suit u) (t:=univ) (f:=B.mark) (fun _ _=>mem_univ _)).symm

theorem Board.all (h:Ax d e f) (u:U) :
    B.n u+B.n (u+d)+B.n (u+e)+B.n (u+f)=15:=by
  rw [h.sum,←show (univ:Finset I).card=∑x,B.n x from
    card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=B.top) (fun _ _=>mem_univ _)]
  simp [I]

theorem Board.bound (h:Ax d e f) (b:B.best u v) : B.n u + 2*B.cnt u v≤13:=by
  by_cases p:0<B.cnt u v
  · obtain ⟨i,rfl,rfl⟩:=(B.on _ _).mp p;exact B.total i
  rw [←B.size h u v,Row.num,Board.row]
  dsimp only
  have L:=b (v+d)
  have M:=b (v+e)
  have R:=b (v+f)
  omega

theorem Board.in_menu (h:Ax d e f) (b:B.best u v) :
    B.row u v d e f ∈ menu (B.row u v d e f).num:=by
  have E:=B.bound h b
  rw [←B.size h u v] at E
  let A:=B.row u v d e f
  change A.num+2*A.o≤13 at E
  have p:A.p≤A.o:=b _
  have q:A.q≤A.o:=b _
  have r:A.r≤A.o:=b _
  change A ∈ menu A.num
  unfold Row.num at E
  refine List.mem_flatMap.mpr ⟨A.o,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨A.p,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filterMap.mpr ⟨A.q,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [show A.num-(A.o+A.p+A.q)=A.r by unfold Row.num;omega,
    ite_eq_left (And.intro (show A.o+A.p+A.q+A.r=A.num from rfl) (And.intro r (show A.num+2*A.o≤13 from E)))]

theorem Board.max8 (h:Ax d e f) (b:B.best u v) : B.n u≤8:=by
  have S:=B.bound h b
  have E:=B.size h u v
  simp only [Row.num,Board.row] at E
  have L:=b (v+d)
  have M:=b (v+e)
  have R:=b (v+f)
  omega

#print axioms Board.in_menu

end Torus.Sixteen
