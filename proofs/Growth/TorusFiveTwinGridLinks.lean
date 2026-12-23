import TorusFiveTwinGridLines
import TorusFiveTwinGridSum
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

variable (B:Plate m)
def Plate.row (u v d e f:U) : Row :=
  ⟨B.cnt u v,B.cnt u (v+d),B.cnt u (v+e),B.cnt u (v+f)⟩
def Plate.best (u v:U) := ∀ w:U, B.cnt u w ≤ B.cnt u v
theorem Plate.pick (u:U) : ∃v:U,B.best u v:=by
  obtain ⟨v,_,hv⟩:=exists_max_image univ (B.cnt u) univ_nonempty
  exact ⟨v,fun w=>hv w (mem_univ _)⟩

theorem Plate.size (h:Ax d e f) (u v:U) : (B.row u v d e f).num=B.n u:=
  (h.sum v (B.cnt u)).trans
    (card_eq_sum_card_fiberwise (s:=B.suit u) (t:=univ) (f:=B.mark) (fun _ _=>mem_univ _)).symm

theorem Plate.all (h:Ax d e f) (u:U) :
    B.n u+B.n (u+d)+B.n (u+e)+B.n (u+f)=m:=by
  rw [h.sum,←show (univ:Finset (Fin m)).card=∑x,B.n x from
    card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=B.top) (fun _ _=>mem_univ _)]
  simp


theorem Plate.row_bound (L:Short B) (h:Ax d e f) (b:B.best u v) :
    m+B.n u+2*B.cnt u v≤20+lim m:=by
  by_cases p:0<B.cnt u v
  · obtain ⟨i,rfl,rfl⟩:=(B.on _ _).mp p;have y:=B.aggregate L i;omega
  rw [←B.size h u v,Row.num,Plate.row]
  dsimp only
  have P:=b (v+d)
  have Q:=b (v+e)
  have R:=b (v+f)
  have G:=L.le
  omega

theorem Plate.in_rows (L:Short B) (ge:5≤m) (h:Ax d e f) (b:B.best u v) :
    B.row u v d e f ∈ rows m (B.row u v d e f).num:=by
  have E:=B.row_bound L h b
  rw [←B.size h u v] at E
  let A:=B.row u v d e f
  change m+A.num+2*A.o≤20+lim m at E
  have p:A.p≤A.o:=b _
  have q:A.q≤A.o:=b _
  have r:A.r≤A.o:=b _
  change A ∈ rows m A.num
  have up:A.o<6:=by unfold Row.num lim at E;omega
  refine List.mem_flatMap.mpr ⟨A.o,List.mem_range.mpr up,?_⟩
  refine List.mem_flatMap.mpr ⟨A.p,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filterMap.mpr ⟨A.q,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [show A.num-(A.o+A.p+A.q)=A.r by unfold Row.num;omega,
    ite_eq_left (And.intro (show A.o+A.p+A.q+A.r=A.num from rfl) (And.intro r E))]

structure Link (B:Plate m) (u d:U) (S:Side) : Prop where
  size : S.num=B.n u
  thin : B.thin u d → S.thin=true
  pair : S.has=true → B.pair u d

theorem Plate.link (B:Plate m) (h:Ax d e f) (b:B.best u v) :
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

theorem Plate.linkY (B:Plate m) (h:Ax d e f) (b:B.best u v) :
    Link B u e ((B.row u v d e f).Y):=by
  have E:=B.link h.alt b
  exact ⟨B.size h u v,E.thin,E.pair⟩

theorem Plate.linkZ (B:Plate m) (h:Ax d e f) (b:B.best u v) :
    Link B u f ((B.row u v d e f).Z):=by
  have E:=B.link h.last b
  exact ⟨B.size h u v,E.thin,E.pair⟩

structure Links (B:Plate m) (u d e f:U) (S T R:Side) : Prop where
  ax : Ax d e f
  x : Link B (u+d) d S
  y : Link B (u+e) e T
  z : Link B (u+f) f R


variable {B:Plate m} {S T R:Side}

theorem Link.room (h:Link B (u+d) d S) (ok:B.useDir d) (hd:d≠0) (p:0<B.cnt u v) :
    S.num+2*B.cnt u (v+d) ≤ B.bound d:=by
  obtain ⟨i,rfl,rfl⟩:=(B.on _ _).mp p
  rw [h.size];exact B.light i hd ok

theorem Link.allow (h:Link B (u+d) d S) (ok:B.useDir d) (hd:d≠0) (p:B.dbl u v d) :
    loose (B.bound d) S (B.cnt u (v+d))=true:=by
  obtain ⟨l,g⟩:=B.permit ok p hd
  simp [loose,h.thin l,h.size,g]

theorem Link.still (h:Link B (u+d) d S) (ok:B.useDir d) (hd:d≠0) (he:e≠0) (ne:e≠d)
    (p:B.dbl u v e) : quiet S (B.cnt u (v+d))=true:=by
  by_cases n:0<B.cnt u (v+d)
  · have K:S.has=false:=by
      rw [Bool.eq_false_iff]
      exact fun e=> B.ban ok hd he ne p n (h.pair e)
    simp [quiet,K]
  simp [quiet,Nat.eq_zero_of_not_pos n]

#print axioms Link.still

end Torus.Weave
