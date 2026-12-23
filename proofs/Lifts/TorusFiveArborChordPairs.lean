import TorusFiveArborChordPart
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
variable {V:Type} [Fintype V] {R:V→V→Prop} {f:V≃Fin n} {c:V→ZMod p}

noncomputable def pairs (f:V≃Fin n) (R:V→V→Prop):Finset (Fin n × Fin n):=
  univ.filter (fun t=> t.1<t.2 ∧ (R (f.symm t.1) (f.symm t.2) ∨ R (f.symm t.2) (f.symm t.1)))

omit [Fintype V] in
theorem ordered (f:V≃Fin n) (R:V→V→Prop):Ordered (pairs f R):=by
  intro t K
  exact (mem_filter.mp K).2.1

def Paint (R:V→V→Prop) (c:V→ZMod p):Prop:=∀x y,R x y → c x≠c y

omit [Fintype V] [Fact p.Prime] in
theorem paint (N:∀x,¬R x x) (A:Proper (pairs f R) (fun i=>c (f.symm i))):Paint R c:=by
  intro x y M
  have K:x≠y:=by rintro rfl;exact N _ M
  have U:f x≠f y:=fun D=>K (f.injective D)
  rcases U.lt_or_gt with W|W
  · have J:(f x,f y)∈pairs f R:=
      mem_filter.mpr ⟨mem_univ _,W,Or.inl (by simpa)⟩
    simpa using A ⟨_,J⟩
  have J:(f y,f x)∈pairs f R:=
    mem_filter.mpr ⟨mem_univ _,W,Or.inr (by simpa)⟩
  simpa using (A ⟨_,J⟩).symm

omit [Fintype V] [Fact p.Prime] in
theorem paint_back (f:V≃Fin n) (A:Paint R c):Proper (pairs f R) (fun i=>c (f.symm i)):=by
  intro e
  rcases (mem_filter.mp e.property).2.2 with K|K
  · exact A _ _ K
  exact (A _ _ K).symm

omit [Fintype V] in
theorem graph (N:∀x,¬R x x) (D:p≠q) (K:Big n q) (f:V≃Fin n):
    Lifts q q p 1 0 (point p q (pairs f R)) ↔ ∃c:V→ZMod p,Paint R c:=by
  rw [lift_iff D (ordered _ _) K]
  constructor
  · rintro ⟨w,W⟩
    refine ⟨fun i=>w (f i),paint (f:=f) N ?_⟩
    simpa only [Equiv.apply_symm_apply] using W
  exact fun ⟨_,A⟩=>⟨_,paint_back _ A⟩

omit [Fintype V] in
theorem part (D:p≠q) (K:Big n q) (f:V≃Fin n) {A:Finset (Idx (pairs f R))}
    (L:∀i j,R i j → Sum.inl (f i)∈A → Sum.inl (f j)∈A → c i≠c j):
    Lifts q q p 1 0 (fun i:↥A=>point p q (pairs f R) i.val):=by
  apply small_lift (c:=fun i=>c (f.symm i)) D (ordered _ _) K
  intro e X Y _
  rcases (mem_filter.mp e.property).2.2 with M|M
  · exact L _ _ M (by simpa) (by simpa)
  exact (L _ _ M (by simpa) (by simpa)).symm

end Chord

end Torus.Compression.Repair
