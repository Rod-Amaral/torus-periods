import TorusFiveRegionFill

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] {B : Board a p} {F G : ZMod p → Idx a p} {z : ZMod p}

structure ArcTrack (B : Board a p) (z : ZMod p) (F : ZMod p → Idx a p) : Prop where
  x : ∀ i, B.X (F i)=i
  y : ∀ i, B.Y (F i)=z
  arc : Arc (Parabola.graph (B.high ∘ F))

theorem ArcTrack.paired_bound (u : ArcTrack B z F) (vx : ∀ i, B.X (G i)=i) (vy : ∀ i, B.Y (G i)=z) (odd : 2<p)
    {P D : Point} (d : short a D) {S : Finset (ZMod p)}
    (cover : ∀ i∈S, F i∈B.on P D ∧ G i∈B.on P D ∧ F i≠G i) :
    5*S.card ≤ 2*p+6 := by
  by_cases many : 2≤S.card
  · have ne {i j} (ij : i≠j) : F i≠G j := fun e => ij
      ((u.x i).symm.trans ((congrArg B.X e).trans (vx j)))
    have inj : Function.Injective F := Function.LeftInverse.injective (g:=B.X) u.x
    have ing : Function.Injective G := Function.LeftInverse.injective (g:=B.X) vx
    have dis : Disjoint (S.image F) (S.image G) := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,e⟩ := mem_image.mp hy
      by_cases eq : i=j
      · exact (cover i hi).2.2 (eq.symm ▸ e.symm)
      exact ne eq e.symm
    have sub : S.image F ∪ S.image G ⊆ B.on P D := by
      intro x hx
      rcases mem_union.mp hx with l|r
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
        exact (cover i hi).1
      obtain ⟨i,hi,rfl⟩ := mem_image.mp r
      exact (cover i hi).2.1
    have thin : ¬mixed (B.on P D) B.Y := by
      intro m
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<S.card)
      obtain ⟨fi,gi,ng⟩ := cover i hi
      exact ng (Paired.inject (B.paired odd P d) m fi gi ((u.x i).trans (vx i).symm)
        ((u.y i).trans (vy i).symm))
    have cap := (card_le_card sub).trans (B.thin odd thin)
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_image_of_injective _ ing,←two_mul] at cap
    refine Parabola.pair_bound odd u.arc (g:=B.high ∘ G) ?_ ?_ cap
    · intro i hi h
      obtain ⟨fi,gi,ng⟩ := cover i hi
      obtain ⟨j,hj,ji⟩ := exists_mem_ne (s:=S) (by omega) i
      have neq := B.det odd fi gi (cover j hj).1 ((vy i).trans (u.y i).symm)
        ((u.y j).trans (u.y i).symm) ng (inj.ne ji.symm) (ne ji).symm
      have eq : B.map (F i)=B.map (G i) := Prod.ext ((u.x i).trans (vx i).symm) h
      exact neq (by rw [eq];simp [Torus.det])
    apply B.arc (P:=P) (D:=D) odd z
    intro x hx
    rcases mem_union.mp hx with l|r
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      exact ⟨_,(cover i hi).1,u.y i,Prod.ext (u.x i) rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp r
    exact ⟨_,(cover i hi).2.1,vy i,Prod.ext (vx i) rfl⟩
  omega

theorem ArcTrack.sparse (u : ArcTrack B z F) (odd : 2<p) {P D : Point} (d : short a D)
    (thin : ¬B.dense z P D) {S : Finset (ZMod p)} (on : ∀ r∈S, F r∈B.on P D) :
    5*S.card≤2*p+6 := by
  have pick (i : ZMod p) : ∃ j, B.X j=i ∧ B.Y j=z ∧ (i∈S → j∈B.on P D ∧ F i≠j) := by
    by_cases h : i∈S
    · have fi := on i h
      obtain ⟨j,⟨sj,ij,hj⟩,_⟩ := B.paired odd P d _ fi 0
      rw [zero_mul,sub_eq_zero,u.x] at hj
      have eq : B.Y j=B.Y (F i) := by_contra fun n => thin
        ⟨⟨j,sj,F i,fi,n⟩,F i,fi,u.y i⟩
      exact ⟨j,hj,eq.trans (u.y i),fun _ => ⟨sj,ij⟩⟩
    exact ⟨F i,u.x _,u.y _,fun hn => (h hn).elim⟩
  choose G x y n using pick
  exact u.paired_bound x y odd d fun i hi => ⟨on i hi,n i hi⟩

theorem Track.concentrate (f : Track B z F) (odd : 2<p) {P D : Point} (d : short a D)
    {R : Finset (ZMod p)} (big : 2*p+6<5*R.card)
    (points : ∀ r∈R,∃ i∈B.on P D, B.X i=r ∧ B.Y i=z ∧ B.high i=B.high (F r)) :
    B.dense z P D ∧ ∀ j∈B.on P D, B.Y j=z → B.high j=B.high (F (B.X j)) := by
  have pick (r : ZMod p) : ∃ i, B.X i=r ∧ B.Y i=z ∧ B.high i=B.high (F r) ∧ (r∈R → i∈B.on P D) := by
    by_cases hr : r∈R
    · obtain ⟨i,hi,x,y,q⟩ := points r hr
      exact ⟨i,x,y,q,fun _ => hi⟩
    exact ⟨F r,f.x _,f.y _,rfl,fun e => (hr e).elim⟩
  choose G x y q on using pick
  have a : ArcTrack B z G := by
    have e : B.high ∘ G=B.high ∘ F := funext q
    exact ⟨x,y,by rw [e];exact f.graph odd⟩
  have full : B.dense z P D := by_contra fun no => big.not_ge (a.sparse odd d no on)
  obtain ⟨H,g,_,unique⟩ := B.dense_track odd d full
  have same := g.interp f odd (show 2<R.card by omega) (by
    intro r hr
    have i := unique _ (on r hr) (y r)
    rw [x] at i
    rw [i,q])
  refine ⟨full,?_⟩
  intro j hj yj
  exact (congrArg B.high (unique j hj yj).symm).trans (same _)

#print axioms Track.concentrate
end Torus.Paired
