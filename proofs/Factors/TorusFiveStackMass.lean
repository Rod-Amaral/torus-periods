import TorusFiveStripCount
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

noncomputable def pile (f : I→Point) (V : Finset I) (x : XY q) :=
    V.filter (fun i => cell q (f i)=x)

noncomputable def collisions (q : ℕ) [Fact q.Prime] (f : I→Point) (V : Finset I) :=
    (univ : Finset (XY q)).biUnion fun x => (pile f V x).offDiag

omit [Fintype I] in
theorem collision_spec (q : ℕ) [Fact q.Prime] {i j : I} :
    (i,j)∈collisions q f V ↔ i∈V ∧ j∈V ∧ cell q (f i)=cell q (f j) ∧ i≠j := by
  simp only [collisions,mem_biUnion,mem_univ,true_and,mem_offDiag,pile,mem_filter]
  constructor
  · rintro ⟨_,⟨a,b⟩,⟨c,d⟩,e⟩
    exact ⟨a,c,b.trans d.symm,e⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨_,⟨a,c⟩,⟨b,rfl⟩,d⟩

omit [Fintype I] in
theorem collision_est (q : ℕ) [Fact q.Prime] (f : I→Point) (V : Finset I) :
    V.card^2 ≤ q*q*((collisions q f V).card+V.card) := by
  have dj : (↑(univ : Finset (XY q)) : Set (XY q)).PairwiseDisjoint
      (fun x => (pile f V x).offDiag) := by
    intro x _ y _ n
    apply disjoint_left.mpr
    intro k a b
    exact n (((mem_filter.mp (mem_offDiag.mp a).1).2).symm.trans
      (mem_filter.mp (mem_offDiag.mp b).1).2)
  have size : ∑ x:XY q, (pile f V x).card=V.card := by
    unfold pile
    rw [sum_card_fiberwise_eq_card_filter V univ (fun i => cell q (f i))]
    simp
  have sq : ∑ x:XY q, (pile f V x).card^2 = (collisions q f V).card+V.card := by
    conv => rhs; rw [collisions,card_biUnion dj,←size,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [offDiag_card,sq]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (XY q)) (fun _ => 1)
    (fun x => (pile f V x).card)
  simp only [one_mul,one_pow,sum_const,card_univ,XY,Fintype.card_prod,ZMod.card,
    smul_eq_mul,mul_one] at h
  rwa [size,sq] at h

#print axioms collision_est
end Torus.Strips
