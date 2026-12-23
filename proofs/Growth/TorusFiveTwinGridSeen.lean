import TorusFiveTwinGridFacing
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable {B:Plate m} {P:Face} {S T:Side}

structure Seen (B:Plate m) (u v d e:U) (P:Face) : Prop where
  a : Info B u v P.a
  b : Info B u (v+d) P.b
  c : Info B u (v+Y) P.c
  r : Info B u (v+e) P.d
  base : 0<B.n u → 0<B.cnt u v

theorem Seen.one (h:Seen B u v d e P) (ax:Ax d Y e) :
    Link B u d (side1 P):=by
  constructor
  · have H:=B.size ax u v
    change P.a.count+P.b.count+P.c.count+P.d.count=B.n u
    rw [h.a.count,h.b.count,h.c.count,h.r.count];exact H
  · intro l
    change decide (P.c.count=0 ∧ P.d.count=0)=true
    rw [h.c.count,h.r.count]
    have edge {w:U} (hw:w≠0) (n:w≠d) : B.cnt u (v+w)=0:=by
      by_contra x
      have g:=Nat.pos_of_ne_zero x
      obtain ⟨i,hi,_⟩:=(B.on _ _).mp g
      apply n;exact l _ hw (B.edge (h.base ((B.pos _).mpr ⟨i,hi⟩)) g)
    exact decide_eq_true ⟨edge ax.2.1 ax.2.2.2.1.symm,edge ax.2.2.1 ax.2.2.2.2.1.symm⟩
  · change decide (0<P.b.count ∨ 0<P.c.count ∧ 0<P.d.count)=true→_
    rw [h.b.count,h.c.count,h.r.count]
    intro p
    rcases of_decide_eq_true p with g|⟨a,c⟩
    · obtain ⟨i,hi,_⟩:=(B.on _ _).mp g
      exact B.edge (h.base ((B.pos _).mpr ⟨i,hi⟩)) g
    exact B.edge a (by rwa [ax.alt.de])

theorem Seen.two (h:Seen B u v d e P) (ax:Ax d Y e) :
    Link B u e (side2 P):=by
  have H:Seen B u v e d ⟨P.a,P.d,P.c,P.b⟩:=⟨h.a,h.r,h.c,h.b,h.base⟩
  have J:=H.one (show Ax e Y d from ⟨ax.2.2.1,ax.2.1,ax.1,ax.2.2.2.2.2.symm,ax.2.2.2.2.1.symm,ax.2.2.2.1.symm⟩)
  exact ⟨(h.one ax).size,J.thin,J.pair⟩

def horizontal (B:Plate m) (u:U) := ∃v:U,B.dbl u v Y
def transverse (B:Plate m) (u d:U) := ∃v:U,B.dbl u v Y ∧ 0<B.cnt u (v+d)

structure TrueMark (B:Plate m) (u d e:U) (M:Mark) : Prop where
  ok : M.ok=true
  left : M.left=true→transverse B u d
  right : M.right=true→transverse B u e
  any : M.any=true→horizontal B u

theorem no_double (L:Long B) (hd:d.2=1) (h:Link B (u+d) d S)
    {p q r s:Bool} (z:w+d=g)
    (a:p=true→B.dbl u v Y) (b:q=true→B.dbl u (v+d) Y)
    (c:r=true→B.dbl u w Y) (y:s=true→B.dbl u g Y) :
    (S.thin || !((p && q) || (r && s)))=true:=by
  subst g
  rw [Bool.or_eq_true]
  by_cases E:S.thin=true
  · exact .inl E
  right
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro P
  simp only [Bool.and_eq_true,Bool.or_eq_true] at P
  apply E;apply h.thin
  rcases P with ⟨i,j⟩|⟨i,j⟩
  · exact B.stitch (L.all _ hd) (dn hd) (by decide) (notY hd) (a i) (b j)
  exact B.stitch (L.all _ hd) (dn hd) (by decide) (notY hd) (c i) (y j)

#print axioms Seen.two

end Torus.Weave
