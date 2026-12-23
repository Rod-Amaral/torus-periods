import TorusFiveArborOrbitRayDuskHue
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable {q d h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

theorem Painter.own [Fintype α] {G:Net α} {H M:Finset α} (C:Painter G H M d) (I:x∈H):
    C.color x=top d:=C.fence (mem_union_left _ I)

structure Frame (q h:ℕ) [Fact q.Prime] where
  odd:2<q
  H:Finset (ZMod q)
  tip:ZMod q→ZMod q
  size:H.card=h
  graph:Net (ZMod q)
  degree:Bound graph univ h
  sparse:Sparse graph univ
  own:Alone graph H
  rare:Finset (ZMod q)
  few:rare.card≤2*h^3
  safe:∀v∉rare,Alone graph (near graph univ v)
  avoid:∀u∈H,∀v∈H,u≠v → ∀w:ZMod q,
    (v-u)*(w^2-tip u)≠(tip v-tip u)*(w-u)
  cap:∀u∈H,∀v∈H,u≠v → ∀w∈H,u≠w → v≠w →
    (v-u)*(tip w-tip u)≠(tip v-tip u)*(w-u)
  chord:∀u∈H,∀v w:ZMod q,v≠w →
    (w-v)*(tip u-v^2)=(w^2-v^2)*(u-v) → graph.edge v w

def Frame.plan (A:Frame q h) {M:Finset F} (C:Painter A.graph A.H M d):Fill.Plan q d where
  odd:=A.odd
  pos:=C.pos
  H:=A.H
  M:=M
  sep:=C.clean.separate
  tip:=A.tip
  bar:=top d
  line:=C.color
  nz:=top_nonzero C.pos
  one:=fun _ U=>C.own U
  spare:=fun _ V=>gap_split C.pos (C.inside V)
  uniq:=fun _ V _=>C.special V
  avoid:=A.avoid
  cap:=A.cap
  chord:=fun u U v w D E=>C.proper (A.chord u U v w D E)
  mid:=by
    intro u U v V w D E
    have H:=C.signal V (A.chord u U v w D E)
    exact ⟨H.1,H.2.2⟩

def extra (n:ℕ):ℕ:=2^(4*n)-(4*n+1)

theorem Frame.scheme (A:Frame q (5*n-1)) (P:0<n) (L:load (5*n-1) (extra n)<q):
    ∃S:Fill.Scheme q,S.hot.card+1=2^S.size+(n-1) ∧ S.size=4*n:=by
  obtain ⟨M,B,U⟩:=reserve A.degree A.size.le A.own A.few A.safe
    (show load (5*n-1) (extra n)<Fintype.card F by rwa [ZMod.card])
  obtain ⟨C⟩:=painter U P A.degree A.sparse B
  refine ⟨(A.plan C).scheme,?_,rfl⟩
  rw [Fill.Plan.count]
  change A.H.card+M.card+1=2^(4*n)+(n-1)
  rw [A.size,B,extra]
  have V:4*n+1≤2^(4*n):=(4*n).lt_two_pow_self
  omega

end
end Torus.Duplex.Dusk
