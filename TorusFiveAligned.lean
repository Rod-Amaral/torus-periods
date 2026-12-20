import TorusFiveFullLine

/-! Projection rules on rows of an aligned family of blocks. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} {s t : K}

theorem compressed {G : Core T} {R : K → Finset K}
    (p : G.FullLine R s t) (ht : Valid T) : Rules (fun i => (R i).card) := by
  by_cases e : ∃ i j, i ≠ j ∧ (R i).Nonempty ∧ (R j).Nonempty
  · obtain ⟨i,j,ne,hi,hj⟩ := e
    have eq (k : K) : ((R k).image (G.lane k s t)).card = (R k).card := by
      by_cases ki : k=i
      · subst k
        exact card_image_iff.mpr (p.injective ht ne hj)
      exact card_image_iff.mpr (p.injective ht ki hi)
    have h := (p.arc ht).rules
    simpa only [eq] using h
  apply isolated (fun i => (card_le_card (subset_univ (R i))).trans (by rw [card_univ,ZMod.card]))
  intro i j ij hi
  exact Nat.eq_zero_of_not_pos fun hj => e ⟨i,j,ij,card_pos.mp hi,card_pos.mp hj⟩

structure Aligned (G : K → Cluster T d a) (f : K → K → K) (s t : K) : Prop where
  ok : s ≠ 0 ∨ d=3
  pos : ∀ i, (G i).x = i
  line : ∀ i, (G i).b = s*i+t
  fix : ∀ i, (G i).fixed (f i)

namespace Aligned
variable {G : K → Cluster T d a} {f : K → K → K} (h : Aligned G f s t)

def core : Core T where
  toLayer := (G 0).base
  cell i j := if j ∈ (G i).rows then univ.image ((G i).idx j) else ∅
  B i := (G i).b
  C := f
  incl := by
    intro i j x hx
    split at hx
    · rename_i hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact ((G i).point hj k).1
    exact (notMem_empty _ hx).elim
  loc := by
    intro i j x hx
    split at hx
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact ⟨rep k,by rw [(G i).loc,h.pos]⟩
    exact (notMem_empty _ hx).elim
  code := by
    intro i j x hx
    split at hx
    · rename_i hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      have e : (G 0).base.Z ((G i).idx j k)=rep (G i).b+5*(G i).Z j k :=
        ((G i).point hj k).2
      refine ⟨(G i).next (f i) j k,?_⟩
      rw [e,(h.fix i).eq hj]
      ring
    exact (notMem_empty _ hx).elim

theorem full : h.core.FullLine (fun i => (G i).rows) s t := by
  refine ⟨h.ok,h.line,?_⟩
  intro i j hj
  change 5 ≤ (if j ∈ (G i).rows then univ.image ((G i).idx j) else ∅).card
  rw [ite_eq_left hj,card_image_of_injective _ ((G i).inj j),card_univ,ZMod.card]

include h in
theorem rules (ht : Valid T) : Rules (fun i => (G i).rows.card) :=
  compressed h.full ht

#print axioms rules
end Aligned
end Torus.Five.Profile
