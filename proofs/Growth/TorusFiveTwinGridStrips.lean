import TorusFiveTwinGridNet
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

section
variable {A B C D:Row}

structure Order (m a b c d:ℕ) : Prop where
  ba : b≤a
  dc : d≤c
  big : m≤2*(a+b)
  cap : a+b≤8
  tot : a+b+c+d=m
  p : b=0 ∨ a≤lim m
  q : d=0 ∨ c≤lim m

theorem mem_strips (h:Order m A.num B.num C.num D.num)
    (a:A∈rows m A.num) (b:B∈rows m B.num) (c:C∈rows m C.num) (d:D∈rows m D.num)
    (z:inside m A B C D=true) : (⟨A,B,C,D⟩:Strip) ∈ strips m:=by
  obtain ⟨ba,dc,big,cap,tot,p,q⟩:=h
  refine List.mem_flatMap.mpr ⟨A.num,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨B.num,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [ite_eq_left (And.intro cap (And.intro big p))]
  refine List.mem_flatMap.mpr ⟨C.num,List.mem_range.mpr (by omega),?_⟩

  rw [show m-(A.num+B.num+C.num)=D.num by omega,ite_eq_left (And.intro tot (And.intro dc q))]
  refine List.mem_flatMap.mpr ⟨A,a,List.mem_flatMap.mpr ⟨B,b,List.mem_flatMap.mpr
    ⟨C,c,List.mem_filterMap.mpr ⟨D,d,?_⟩⟩⟩⟩
  simp [z]

end
variable (B:Plate m)

theorem Plate.ratio (L:Short B) (u:U) : B.n (u+X)=0 ∨ B.n u≤lim m:=by
  by_cases h:B.n (u+X)=0
  · exact .inl h
  obtain ⟨i,hi⟩:=(B.pos _).mp (Nat.pos_of_ne_zero h)
  have E:=B.light i (by decide:X≠0) (L.all _)
  rw [hi,back,L.vertical] at E
  exact .inr (by omega)

theorem Plate.select (L:Short B) (ge:5≤m) (h:Ax X e f)
    (b:B.n (u+X)≤B.n u) (c:B.n (u+f)≤B.n (u+e)) (big:m≤2*(B.n u+B.n (u+X)))
    (up:B.n u+B.n (u+X)≤8) {p q r s:U}
    (hp:B.best u p) (hq:B.best (u+X) q) (hr:B.best (u+e) r) (hs:B.best (u+f) s) :
    (⟨B.row u p X e f,B.row (u+X) q X e f,B.row (u+e) r X e f,B.row (u+f) s X e f⟩:Strip)
      ∈ strips m:=by
  let A:=B.row u p X e f
  let K:=B.row (u+X) q X e f
  let M:=B.row (u+e) r X e f
  let N:=B.row (u+f) s X e f

  have E:Order m A.num K.num M.num N.num:=by
    simp only [A,K,M,N,B.size h]
    refine ⟨b,c,big,up,B.all h u,B.ratio L u,?_⟩
    have Q:=B.ratio L (u+e)
    rwa [h.alt.de] at Q
  apply mem_strips E (B.in_rows L ge h hp) (B.in_rows L ge h hq)
    (B.in_rows L ge h hr) (B.in_rows L ge h hs)
  have x:Links B u X e f K.X M.Y N.Z:=
    ⟨h,B.link h hq,B.linkY h hr,B.linkZ h hs⟩
  have y:Links B (u+X) X e f A.X N.Y M.Z:=
    ⟨h,by rw [back];exact B.link h hp,by rw [h.de];exact B.linkY h hs,
      by rw [h.df];exact B.linkZ h hr⟩
  have z:Links B (u+e) X e f N.X A.Y K.Z:=
    ⟨h,by rw [h.alt.de];exact B.link h hs,by rw [back];exact B.linkY h hp,
      by rw [h.ef];exact B.linkZ h hq⟩
  have w:Links B (u+f) X e f M.X K.Y A.Z:=
    ⟨h,by rw [h.last.de];exact B.link h hr,by rw [h.last.df];exact B.linkY h hq,
      by rw [back];exact B.linkZ h hp⟩

  simp only [inside,Bool.and_eq_true]
  exact ⟨⟨⟨x.pass L p,y.pass L q⟩,z.pass L r⟩,w.pass L s⟩

#print axioms Plate.select

end Torus.Weave
