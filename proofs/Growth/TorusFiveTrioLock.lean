import TorusFiveTrioLayer
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {D:ℕ} {U:ℤ}

theorem Label.abc (H:Label z) (i j:T) : j=H.A i ∨ j=H.B i ∨ j=H.C i := by
  have ac:H.A i≠H.C i:=fun h=>H.rare i (congrArg (color z i) h)
  have bc:H.B i≠H.C i:=fun h=>H.rare i ((H.same i).symm.trans (congrArg (color z i) h))
  have g:=mem_univ j
  rw [three _ _ _ (H.diff i).symm ac bc] at g
  simpa using g

theorem Aligned.lock (H:Label z) (h:Feasible 3 2 (b+3) z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) (B:Shared z (frequent H i) D U) (hd:2≤D)
    (no:Aligned z i D b) :
    Shared z (frequent H i) (D+1) (z (put (i-1) (H.C (i-1)).val)) := by
  obtain ⟨a,u,c,d⟩:=sync (readAt z D U i (H.A i)) (readAt z D U i (H.B i))
    (readAt z D U (i+1) (H.A (i+1))) (readAt z D U (i+1) (H.B (i+1)))
    (readAt z D U (i-1) (H.C (i-1))) (fun r nr=>layer_sync H h flat p B hd no r (.inl nr))
  intro l j w
  have eq:readAt z D U l j=readAt z D U (i-1) (H.C (i-1)):=by
    have e:∀l i:T,l=i ∨ l=i+1 ∨ l=i-1:=by decide
    rcases e l i with rfl|rfl|rfl
    · rcases H.abc l j with rfl|rfl|rfl
      · exact a
      · exact u
      exact False.elim (H.rare l w.symm)
    · rw [p.1] at w
      rcases H.abc (i+1) j with rfl|rfl|rfl
      · exact c
      · exact d
      exact False.elim (H.rare _ w.symm)
    rw [p.2.1] at w
    rcases H.abc (i-1) j with rfl|rfl|rfl
    · exact False.elim (H.rare _ w)
    · exact False.elim (H.rare _ ((H.same _).symm.trans w))
    rfl
  have V:=(shared_match h.lip flat B hd (i:=i-1) (j:=H.C (i-1)) p.2.1.symm l j 0).mpr
    ⟨w,by simpa using eq⟩
  rw [matchAt,show 0+1+D=D+1 by omega] at V
  simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul] at V
  simpa using Int.modEq_iff_dvd.mp V.symm

#print axioms Aligned.lock

end Torus.Pencil.Trio
