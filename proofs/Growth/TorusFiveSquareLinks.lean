import TorusFiveSquareAxes
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

variable {u v w:U} {B:Board} {S T R:Side}

structure Link (B:Board) (u d:U) (S:Side) : Prop where
  size : S.num=B.n u
  thin : B.thin u d → S.thin=true
  pair : S.has=true → B.pair u d

theorem Board.edge (B:Board) (a:0<B.cnt u v) (b:0<B.cnt u (v+d)) : B.pair u d:=by
  obtain ⟨i,hi,mi⟩:=(B.on _ _).mp a
  obtain ⟨j,hj,mj⟩:=(B.on _ _).mp b
  exact ⟨i,j,hi,hj,by rw [mi,mj]⟩

theorem Board.link (B:Board) (h:Ax d e f) (b:B.best u v) :
    Link B u d ((B.row u v d e f).X):=by
  refine ⟨B.size h u v,?_,?_⟩
  · intro l
    change decide (B.cnt u (v+e)=0 ∧ B.cnt u (v+f)=0)=true
    apply decide_eq_true
    constructor
    · by_contra! p
      have E:=Nat.pos_of_ne_zero p
      exact h.2.2.2.1 (l _ h.2.1 (B.edge (E.trans_le (b _)) E)).symm
    · by_contra! p
      have E:=Nat.pos_of_ne_zero p
      exact h.2.2.2.2.1 (l _ h.2.2.1 (B.edge (E.trans_le (b _)) E)).symm
  · change decide (0<B.cnt u (v+d) ∨ 0<B.cnt u (v+e) ∧ 0<B.cnt u (v+f))=true→_
    intro l
    rcases of_decide_eq_true l with p|⟨a,c⟩
    · exact B.edge (p.trans_le (b _)) p
    exact B.edge a (by rwa [h.alt.de])

theorem Board.linkY (B:Board) (h:Ax d e f) (b:B.best u v) :
    Link B u e ((B.row u v d e f).Y):=by
  have E:=B.link h.alt b
  exact ⟨B.size h u v,E.thin,E.pair⟩

theorem Board.linkZ (B:Board) (h:Ax d e f) (b:B.best u v) :
    Link B u f ((B.row u v d e f).Z):=by
  have E:=B.link h.last b
  exact ⟨B.size h u v,E.thin,E.pair⟩

structure Links (B:Board) (u d e f:U) (S T R:Side) : Prop where
  ax : Ax d e f
  x : Link B (u+d) d S
  y : Link B (u+e) e T
  z : Link B (u+f) f R

theorem Link.free (h:Link B (u+d) d S) (hd:d≠0) (p:B.dbl u v d) :
    Torus.Sixteen.free S (B.cnt u (v+d))=true:=by
  obtain ⟨l,m⟩:=B.permit p hd
  simp [Torus.Sixteen.free,h.thin l,h.size,m]

theorem Link.space (h:Link B (u+d) d S) (hd:d≠0) (p:0<B.cnt u v) :
    S.num+2*B.cnt u (v+d) ≤ 8:=by
  obtain ⟨i,rfl,rfl⟩:=(B.on _ _).mp p
  rw [h.size];exact B.light i hd

theorem Links.full (h:Links B u d e f S T R) (v:U) :
    (!(decide (0<B.cnt u v ∧ 0<B.cnt u (v+d) ∧ 0<B.cnt u (v+e) ∧ 0<B.cnt u (v+f)) &&
      S.has && T.has && R.has))=true:=by
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro X
  simp only [Bool.and_eq_true,decide_eq_true_eq] at X
  obtain ⟨⟨⟨⟨o,p,q,r⟩,x⟩,y⟩,z⟩:=X
  apply B.full (f:=u)
  · intro g
    rcases h.ax.any v g with E|E|E|E <;> subst g <;> assumption
  intro g hg
  rcases h.ax.some hg with rfl|rfl|rfl
  · exact h.x.pair x
  · exact h.y.pair y
  · exact h.z.pair z

theorem Links.small (h:Links B u d e f S T R) (v:U) :
    (!decide (4≤B.cnt u v ∧ 0<S.num ∧ 0<T.num ∧ 0<R.num))=true:=by
  rw [h.x.size,h.y.size,h.z.size]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨l,x,y,z⟩
  apply B.small l
  intro g hg
  rcases h.ax.some hg with rfl|rfl|rfl <;> assumption

#print axioms Links.full

end Torus.Sixteen
