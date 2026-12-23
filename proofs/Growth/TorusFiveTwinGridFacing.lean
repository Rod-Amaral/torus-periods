import TorusFiveTwinGridInfo
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable {B:Plate m} {a b c:Cell} {S T:Side}

structure Facing (B:Plate m) (u d e:U) (S T:Side) : Prop where
  long : Long B
  ax : Ax d Y e
  hd : d.2=1
  he : e.2=1
  x : Link B (u+d) d S
  y : Link B (u+e) e T

theorem Facing.classify (h:Facing B u d e S T) {g:U} (hg:g.2=1) : g=d ∨ g=e:=by
  rcases h.ax.some (dn hg) with rfl|rfl|rfl
  · exact .inl rfl
  · exact False.elim (notY hg rfl)
  · exact .inr rfl

theorem Facing.force (h:Facing B u d e S T) (p:Info B u v a)
    (q:Info B u (v+d) b) (r:Info B u (v+e) c) (z:cross S T a b c=true) :
    B.dbl u v Y:=by
  simp only [cross,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,decide_eq_true_eq,
    h.x.size,h.y.size,q.count,r.count] at z
  obtain ⟨⟨⟨s,t,n⟩,flat⟩,W⟩:=z
  have P {g:U} (g1:g.2=1) : 0<B.n (u+g):=by
    rcases h.classify g1 with rfl|rfl <;> assumption
  have px:=P (by decide:X.2=1)
  have pz:=P (by decide:Z.2=1)
  by_contra E
  have J:=p.twins flat E n
  rcases W with (l|⟨x,y⟩)|⟨x,y⟩
  · exact p.large h.long px pz flat E l
  · exact Bool.noConfusion (y.symm.trans (h.x.thin (B.last_thin h.long px pz h.hd J x)))
  exact Bool.noConfusion (y.symm.trans (h.y.thin (B.last_thin h.long px pz h.he J x)))

theorem Facing.clear (h:Facing B u d e S T) (p:Info B u v a)
    (q:Info B u (v+d) b) (r:Info B u (v+e) c) :
    Torus.Weave.clear S T a b c=true:=by
  by_cases z:a.count=0
  · simp [Torus.Weave.clear,z]
  have P:0<B.cnt u v:=p.count ▸ Nat.pos_of_ne_zero z
  have s:=h.x.room (h.long.all _ h.hd) (dn h.hd) P
  have t:=h.y.room (h.long.all _ h.he) (dn h.he) P
  rw [h.long.max d h.hd] at s
  rw [h.long.max e h.he] at t
  rw [Torus.Weave.clear,q.count,r.count,decide_eq_true (And.intro s t)]
  by_cases g:a.split=true
  · obtain ⟨w,hv,l⟩:=p.split g
    rcases h.classify hv with rfl|rfl
    · obtain ⟨L,R⟩:=B.permit (h.long.all _ hv) l (dn hv)
      rw [h.long.max _ hv] at R
      simp [free,h.x.thin L,h.x.size,show B.n (u+w)+2*B.cnt u (v+w)≤4 by omega]
    obtain ⟨L,R⟩:=B.permit (h.long.all _ hv) l (dn hv)
    rw [h.long.max _ hv] at R
    simp [free,h.y.thin L,h.y.size,show B.n (u+w)+2*B.cnt u (v+w)≤4 by omega]
  simp [g]

#print axioms Facing.force

end Torus.Weave
