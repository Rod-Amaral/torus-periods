import TorusFivePairedTrack

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] {B : Board a p} {F G : ZMod p → Idx a p} {z : ZMod p}

theorem Track.capacity (u : Track B z F) (v : Track B z G) (odd : 2<p)
    {P D : Point} (d : short a D) {S : Finset (ZMod p)}
    (cover : ∀ i∈S, F i∈B.on P D ∧ G i∈B.on P D ∧ F i≠G i) :
    5*S.card ≤ 2*p+6 := by
  by_cases many : 2≤S.card
  · have ne {i j} (ij : i≠j) : F i≠G j := fun e => ij
      ((u.x i).symm.trans ((congrArg B.X e).trans (v.x j)))
    have inj : Function.Injective F := Function.LeftInverse.injective (g:=B.X) u.x
    have ing : Function.Injective G := Function.LeftInverse.injective (g:=B.X) v.x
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
      exact ng (Paired.inject (B.paired odd P d) m fi gi ((u.x i).trans (v.x i).symm)
        ((u.y i).trans (v.y i).symm))
    have cap := (card_le_card sub).trans (B.thin odd thin)
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_image_of_injective _ ing,←two_mul] at cap
    refine Parabola.pair_bound odd (u.graph odd) (g:=B.high ∘ G) ?_ ?_ cap
    · intro i hi h
      obtain ⟨fi,gi,ng⟩ := cover i hi
      obtain ⟨j,hj,ji⟩ := exists_mem_ne (s:=S) (by omega) i
      have neq := B.det odd fi gi (cover j hj).1 ((v.y i).trans (u.y i).symm)
        ((u.y j).trans (u.y i).symm) ng (inj.ne ji.symm) (ne ji).symm
      have eq : B.map (F i)=B.map (G i) := Prod.ext ((u.x i).trans (v.x i).symm) h
      exact neq (by rw [eq];simp [Torus.det])
    apply B.arc (P:=P) (D:=D) odd z
    intro x hx
    rcases mem_union.mp hx with l|r
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp l
      exact ⟨_,(cover i hi).1,u.y i,Prod.ext (u.x i) rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp r
    exact ⟨_,(cover i hi).2.1,v.y i,Prod.ext (v.x i) rfl⟩
  omega

theorem Track.two_lines (u : Track B z F) (v : Track B z G) (large : 31≤p)
    {P Q D : Point} (d : short a D) {S T : Finset (ZMod p)}
    (first : ∀ i∈S, F i∈B.on P D ∧ G i∈B.on P D ∧ F i≠G i)
    (second : ∀ i∈T, F i∈B.on Q D ∧ G i∈B.on Q D ∧ F i≠G i) :
    (S∪T).card+4 < p := by
  have x := u.capacity v (by omega) d first
  have y := u.capacity v (by omega) d second
  have := card_union_le S T
  have hp := Tree.prime p
  have no : p≠32 := by intro h;rw [h] at hp;exact (by decide : ¬Nat.Prime 32) hp
  by_cases eq : p=31
  · have hs : S.card ≤ 13 := by omega
    have ht : T.card ≤ 13 := by omega
    omega
  omega

#print axioms Track.capacity
#print axioms Track.two_lines
end Torus.Paired
