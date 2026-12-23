import TorusFiveArborOrbitRayHaloCheap
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


structure Cluster (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i j:Fin t) (R h n s:ℕ) (U:Finset (ZMod q)):Prop extends Cheap F x y P i R h n s where
  member:j∈live F y P
  cover:q≤3*U.card
  hit:∀u∈U,tail F x i u=tail F y j 0
  many:∀u∈U,h≤(U.filter (fun v=>F.S (i,x,v)=F.S (i,x,u))).card

theorem Cheap.major (Z:Cheap F x y P i R h n s):
    ∃j∈live F y P,∃U:Finset (ZMod q),q≤2*U.card ∧
      ∀u∈U,tail F x i u=tail F y j 0:=by
  obtain ⟨j,J,_,D⟩:=Z.toSingle.two_slots
  let V:=(univ:Finset (ZMod q)).filter (fun u=>tail F x i u=tail F y i 0)
  by_cases H:q≤2*V.card
  · exact ⟨i,Z.toSingle.mem,V,H,fun _ U=>(mem_filter.mp U).2⟩
  have E:(Vᶜ).card=q-V.card:=by rw [card_compl,ZMod.card]
  refine ⟨j,J,Vᶜ,by omega,fun u U=>(D u).resolve_left ?_⟩
  exact fun M=>mem_compl.mp U (mem_filter.mpr ⟨mem_univ _,M⟩)

theorem Cheap.cluster (Z:Cheap F x y P i R h n s):
    ∃j U,Cluster F x y P i j R h n s U:=by
  obtain ⟨j,J,V,H,E⟩:=Z.major
  let f:ZMod q→ZMod (2^a):=fun u=>F.S (i,x,u)
  let U:=V.filter (fun u=>h≤(V.filter (fun v=>f v=f u)).card)
  let W:=V\U
  have W₁:W.card≤R*h:=by
    let A:=stash F x (live F x P)
    have D:=sum_card_fiberwise_eq_card_filter W A f
    rw [filter_true_of_mem (fun z _=>Z.old z)] at D
    rw [←D]
    apply le_trans _ (Nat.mul_le_mul_right h Z.cheap)
    rw [←smul_eq_mul]
    apply sum_le_card_nsmul
    intro r _
    by_cases M:(W.filter (fun v=>f v=r)).Nonempty
    · obtain ⟨u,T⟩:=M
      obtain ⟨I,Q⟩:=mem_filter.mp T
      have N:¬h≤(V.filter (fun v=>f v=r)).card:=by
        intro L
        exact (mem_sdiff.mp I).2 (mem_filter.mpr ⟨(mem_sdiff.mp I).1,by rwa [Q]⟩)
      apply le_trans _ (lt_of_not_ge N).le
      apply card_le_card
      exact fun _ B=>mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp B).1).1,(mem_filter.mp B).2⟩
    rw [not_nonempty_iff_eq_empty.mp M,card_empty];omega
  have D:U⊆V:=filter_subset _ _
  have M:W.card=V.card-U.card:=card_sdiff_of_subset D
  have G:=Z.gain.count
  have K:V.card≤W.card+U.card:=by omega
  refine ⟨j,U,Z,J,by nlinarith,fun u I=>E u (D I),?_⟩
  intro u I
  apply le_trans (mem_filter.mp I).2
  apply card_le_card
  intro v A
  obtain ⟨L,Q⟩:=mem_filter.mp A
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨L,by rw [Q];exact (mem_filter.mp I).2⟩,Q⟩

end
end Torus.Duplex.Ridge.Halo
