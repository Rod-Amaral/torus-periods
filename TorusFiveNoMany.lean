import TorusFiveChoice

/-! Any candidate table has at most one block with variable second digit. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x y i j k b c : K}

theorem cover_two (S : Finset K) (small : S.card ≤ 2) :
    ∃ s t, ∀ r ∈ S, r=s ∨ r=t := by
  by_contra! h
  obtain ⟨s,hs,_⟩ := h 0 0
  obtain ⟨t,ht,ts,_⟩ := h s s
  obtain ⟨r,hr,rs,rt⟩ := h s t
  have sub : ({r,t,s}:Finset K) ⊆ S :=
    insert_subset hr (insert_subset ht (singleton_subset_iff.mpr hs))
  have p := (card_le_card sub).trans small
  rw [card_insert_of_notMem (by simp [rs,rt]),card_pair ts] at p
  omega

theorem narrow (ht : Valid T) {h l : K → K} (p : P.Choice b h l)
    (f : P.solid b x) : ∃ s t, Narrow h l x s t := by
  obtain ⟨m,q⟩ := p.order x f
  have bound := q.bound ht
  have low := q.low
  obtain ⟨s,t,r⟩ := cover_two ((P.whole f).slants (h x)) (by omega)
  refine ⟨s,t,fun y ne c e d => ?_⟩
  have eq (w : K) (a : (c-h x)/(y-x)=w) : c=h x+w*(y-x) := by
    rw [← a,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
    ring
  exact (r _ (P.reach f ne (p.pair y c e) d)).imp (eq s) (eq t)

theorem no_many (ht : Valid T) (f : P.solid b x) : ¬ P.many b := by
  intro two
  obtain ⟨h,l,p⟩ := P.choose_pair ht f two
  obtain ⟨y,z,ny,nz,yz⟩ := two
  apply mixture p.diff (fun i hi => P.narrow ht p hi) _ f ny nz yz
  intro i j hi hj a u v
  have diff : i ≠ j := fun e => hj (e ▸ hi)
  have st := P.firm_if_many ht f ⟨y,z,ny,nz,yz⟩ hj
  have d := P.distinct ht (P.activity ht f hj) st diff (p.pair i _ (Or.inl rfl))
    (p.pair i _ (Or.inr rfl)) (p.diff i) (p.pair j _ v)
  exact u.elim (fun e => d.1 e.symm) (fun e => d.2.1 e.symm)

#print axioms no_many
end Torus.Five.Profile.Board
