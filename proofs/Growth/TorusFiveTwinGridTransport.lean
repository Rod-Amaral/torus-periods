import TorusFiveTwinGridSample
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable (A:Sample) {D:Field} (p:D.z=(fun i=>xy 16 (A.point i))) (c:F)

theorem shift (x y:V) (c:F) : lift c x-lift c y=stretch (x-y):=by
  ext <;> simp [stretch,lift,mul_sub]

theorem Sample.orig (i:J) : (digit 1 (xy 16 (A.point i))).2=A.tag i:=by
  rw [lift_xy,oned];rfl

theorem Sample.xy_pick (j:Fin (A.len c)) :
    xy 16 (A.point (A.pick c j))=lift c (xy 16 (A.reduced c j)):=by
  have E:=lift_xy (A.point (A.pick c j))
  change xy 16 _=lift (A.tag (A.pick c j)) (xy 16 (A.reduced c j)) at E
  rwa [A.tag_pick] at E

include p in
theorem Sample.hit {i j:J} (h:A.tag j≠A.tag i) :
    (digit 1 (D.z j-D.z i)).2=1:=by
  have E:Lead 8 (D.z j-D.z i) (digit 1 (D.z j-D.z i)):=
    (by unfold Lead;decide +kernel:∀v:V,Lead 8 v (digit 1 v)) _
  rw [E.unique (first _ _),Prod.snd_sub,p]
  simp only [A.orig]
  exact (by decide:∀a b:F,a≠b→a-b=1) _ _ h

include p in
theorem Sample.make_long : ∃B:Plate 19,Long B ∧ B.z=D.z:=by
  have inj:Function.Injective D.z:=by
    apply D.injective
    intro i
    have H:=A.min (A.tag i+1)
    obtain ⟨k,hk⟩:=card_pos.mp (show 0<(A.low (A.tag i+1)).card from lt_of_lt_of_le (by decide:0<5) H)
    refine ⟨k,A.hit p ?_⟩
    rw [(mem_filter.mp hk).2];simp
  have al (i:J) (d:U) (_:d≠0) (hd:d.2=1) :
      ∑ j ∈ univ.erase i, score (D.z j-D.z i) d ≤ 8:=
    (sum_le_sum (fun j _=>subscore d hd (D.z j-D.z i))).trans
      ((D.budget i (lane d)).trans (lanes d))
  exact ⟨⟨D.z,fun d=>d.2=1,fun _=>8,inj,al,fun x=>D.exterior x⟩,
    ⟨fun _ h=>h,fun _ _=>rfl⟩,rfl⟩

theorem Sample.transport (i:Fin (A.len c)) (f:J→ℕ) :
    ∑j ∈ univ.erase i,f (A.pick c j)=∑j ∈ (A.low c).erase (A.pick c i),f j:=by
  apply sum_bij (fun j _=>A.pick c j)
  · intro j hj
    exact mem_erase.mpr ⟨(A.injective c).ne (mem_erase.mp hj).1,
      mem_filter.mpr ⟨mem_univ _,A.tag_pick c j⟩⟩
  · intro j _ k _;exact fun h=>(A.injective c) h
  · intro k hk
    obtain ⟨n,hg⟩:=mem_erase.mp hk
    obtain ⟨j,rfl⟩:=A.onto c k (mem_filter.mp hg).2
    exact ⟨j,mem_erase.mpr ⟨fun e=>n (congrArg (A.pick c) e),mem_univ _⟩,rfl⟩
  intros;rfl

include p in
theorem Sample.restrict (i:Fin (A.len c)) :
    2*(∑j ∈ univ.erase i, score (xy 16 (A.reduced c j)-xy 16 (A.reduced c i)) X)
    + (19-A.len c)≤16:=by
  let k:=A.pick c i
  let f (j:J):=(rays (D.z j-D.z k)).card
  let S:=A.low c
  have hk:k∈S:=mem_filter.mpr ⟨mem_univ _,A.tag_pick c i⟩
  have E:univ.erase k=(S.erase k) ∪ (univ\S):=by
    ext j;simp only [mem_erase,mem_union,mem_sdiff,mem_univ,and_true,true_and]
    by_cases h:j=k
    · subst j;simp [hk]
    simp [h,Classical.em]
  have F:Disjoint (S.erase k) (univ\S):=by
    exact disjoint_left.mpr fun _ h g=>(mem_sdiff.mp g).2 (mem_erase.mp h).2
  have H:=D.total k
  rw [E,sum_union F] at H
  apply le_trans _ H
  apply Nat.add_le_add
  · rw [mul_sum]
    change _ ≤ ∑ j ∈ (A.low c).erase (A.pick c i),f j
    rw [←A.transport c i]
    apply sum_le_sum
    intro j _
    unfold f k
    rw [p]
    simp only [A.xy_pick,shift]
    exact double _
  have K:(univ\S).card=19-A.len c:=by rw [card_sdiff_of_subset (subset_univ _),card_univ];rfl
  rw [←K,show (univ\S).card=∑_ ∈ (univ\S), (1:ℕ) by simp]
  apply sum_le_sum
  intro j hj
  apply Torus.Weave.hit
  apply A.hit p
  rw [show A.tag k=c from A.tag_pick c i]
  exact fun h=>(mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩)

include p in
theorem Sample.make_short : ∃B:Plate (A.len c),Short B ∧ B.z=(fun j=>xy 16 (A.reduced c j)):=by
  obtain ⟨C,E⟩:=square_of_cap _ (A.small c)
  have bound (i:Fin (A.len c)) : ∑j ∈ univ.erase i, score (C.vec i j) X ≤ lim (A.len c):=by
    simp only [Square.vec,E,lim]
    have K:=A.restrict p c i
    omega
  obtain ⟨B,h,e⟩:=C.to_short (A.max c) (A.min c) bound
  exact ⟨B,h,e.trans E⟩

#print axioms Sample.make_short
#print axioms Sample.make_long
#print axioms Sample.restrict

end Torus.Weave
