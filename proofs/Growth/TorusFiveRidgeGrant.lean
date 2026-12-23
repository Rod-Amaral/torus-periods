import TorusFiveRidgeLock
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable {F:Board q a b t} {i j:Fin t}

open Fair (twin)
variable [Fact q.Prime]

theorem one_column (odd:2<q) (xy:x≠y) (hi:F.Both i) (hj:F.Both j)
    (s:F.S (i,x,u)=F.S (j,x,u)) : i=j := by
  by_contra ij
  have A := far odd xy ij (hi x) (hj x) (hi y) s
  exact (F.ok (i,x,u) (j,x,u) (i,y,0) (by simp [ij]) (by simp [xy]) (by simp [Ne.symm ij])
    (twin s) (A.line (hi x) (hj x) (hi y) u 0)).2.1 rfl

noncomputable def Board.G (F:Board q a b t) := F.solids 0 univ ∩ F.solids 1 univ

theorem Board.retained (F:Board q a b t) (odd:2<q) :
    (q+2)*t ≤ (q-2)*F.G.card+4*q^b := by
  have h := solid_floor odd F 0
  have f := solid_floor odd F 1
  have sum := card_union_add_card_inter (F.solids 0 univ) (F.solids 1 univ)
  have ub := card_le_univ (F.solids 0 univ ∪ F.solids 1 univ)
  rw [Fintype.card_fin] at ub
  have L := Nat.mul_le_mul_left (q-2) ub
  have E := congrArg (fun z => (q-2)*z) sum
  simp only [mul_add] at E
  have H : (q-2)*t+2*t=q*t := by rw [←add_mul,Nat.sub_add_cancel odd.le]
  unfold G
  rw [add_mul]
  omega

omit [Fact q.Prime] in
theorem both (hi:i∈F.G) : F.Both i := by
  classical
  intro x
  have p := mem_inter.mp hi
  unfold Board.solids at p
  rcases (show ∀ z:ZMod 2,z=0 ∨ z=1 by decide) x with rfl|rfl
  · exact (mem_filter.mp p.1).2
  exact (mem_filter.mp p.2).2

noncomputable def Board.keys (F:Board q a b t) (x:ZMod 2) :=
  F.G.image (fun i => F.e (i,x))

theorem Board.keys_card (F:Board q a b t) (odd:2<q) (x:ZMod 2) : (F.keys x).card=F.G.card :=
  card_image_of_injOn (fun _ hi _ hj e => unique odd (both hi x) (both hj x) e)

open Classical in
noncomputable def Board.grant (F:Board q a b t) (x y:ZMod 2) (z:ZMod (q^b)) : Finset (ZMod (2^a)) :=
  univ.filter (fun s => ∃ i∈F.G, F.e (i,x)=z ∧ ∃ u,
    F.S (i,x,u)=s ∧ (z ∈ F.keys y ∨ u=0))

theorem mem_grant {s:ZMod (2^a)} {z:ZMod (q^b)} :
    s ∈ F.grant x y z ↔ ∃ i∈F.G, F.e (i,x)=z ∧ ∃ u,
      F.S (i,x,u)=s ∧ (z ∈ F.keys y ∨ u=0) := by
  classical
  simp only [Board.grant,mem_filter,mem_univ,true_and]

theorem grants (F:Board q a b t) (odd:2<q) (xy:x≠y) :
    ∑ z, (F.grant x y z).card ≤ 2^a := by
  have h : (↑(univ:Finset (ZMod (q^b))):Set _).PairwiseDisjoint (F.grant x y) := by
    intro z _ w _ ne
    apply disjoint_left.mpr
    intro s hz hw
    obtain ⟨i,hi,e,u,f,m⟩ := mem_grant.mp hz
    obtain ⟨j,hj,g,v,r,l⟩ := mem_grant.mp hw
    have d := f.trans r.symm
    have eq:i=j := by
      rcases m with m|rfl
      · obtain ⟨k,hk,h⟩ := mem_image.mp m
        exact exclusive odd xy (both hi) (both hj) (both hk) (e.trans h.symm) d
      rcases l with l|rfl
      · obtain ⟨k,hk,h⟩ := mem_image.mp l
        exact (exclusive odd xy (both hj) (both hi) (both hk) (g.trans h.symm) d.symm).symm
      exact one_column odd xy (both hi) (both hj) d
    subst j
    exact ne (e.symm.trans g)
  rw [←card_biUnion h]
  simpa using card_le_univ (univ.biUnion (F.grant x y))

#print axioms grants
end Torus.Duplex.Ridge
