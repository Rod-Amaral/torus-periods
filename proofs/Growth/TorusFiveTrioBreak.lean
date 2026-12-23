import TorusFiveTrioLock
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem repeated_frequent (H:Label z) (v:∃t:T,t≠j ∧ color z l t=color z l j) :
    color z l j=frequent H l := by
  obtain ⟨t,ne,w⟩:=v
  rcases H.abc l j with rfl|rfl|rfl
  · rfl
  · exact H.same _
  rcases H.abc l t with rfl|rfl|rfl
  · exact False.elim (H.rare _ w)
  · exact False.elim (H.rare _ ((H.same _).symm.trans w))
  contradiction

theorem deep_gap (H:Label z) (h:Feasible 3 2 (b+3) z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) (hb:2≤b) :
    ∃D,2≤D ∧ D≤b ∧ ∃l j r:T,(l=i ∨ l=i+1) ∧ color z l j=frequent H l ∧
      (D=b ∨ r≠0) ∧ 1≤gap 2 D r z (put l j.val) := by
  by_contra no
  have E (D:ℕ) (hd:2≤D) (le:D≤b) : Aligned z i D b:=by
    intro l j r w v o
    by_contra g
    exact no ⟨D,hd,le,l,j,r,w,repeated_frequent H v,o.symm,Nat.pos_of_ne_zero g⟩
  let U:=z (put (i-1) (H.C (i-1)).val)
  have every (D:ℕ) (hd:2≤D) (le:D≤b) : Shared z (frequent H i) D U:=by
    induction D,hd using Nat.le_induction with
    | base=>
      intro l j eq
      exact (low_two h.lip flat (i-1) (H.C (i-1)) l j).mpr (eq.trans p.2.1)
    | succ D hd ih=>exact Aligned.lock H h flat p (ih (by omega)) hd (E _ hd (by omega))
  exact incompatible (readAt z b U i (H.A i)) (readAt z b U i (H.B i))
    (readAt z b U (i+1) (H.A (i+1))) (readAt z b U (i+1) (H.B (i+1)))
    (readAt z b U (i-1) (H.C (i-1)))
    (fun r=>layer_sync H h flat p (every b hb le_rfl) hb (E _ hb le_rfl) r (.inr rfl))

#print axioms deep_gap

end Torus.Pencil.Trio
