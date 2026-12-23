import TorusFiveCodeFork
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem Tight.endgame (B:Tight z 1) (H:Label z) (h:Feasible 3 2 6 z)
    (flat:¬Active (root 3 z)) (act:∀i:T,Active (root 3 (child z i)))
    (lim:∀ x<3^2,∀r:T,r≠0→load 2 2 r z x<3) : False := by
  obtain ⟨_,i,p⟩:=B.shape H h flat act
  have f:color z i (H.A i)=frequent H i:=rfl
  have o:openRay (frequent H) (single H) i:=by unfold openRay;rw [p.2.2.1,p.2.2.2];decide
  have no (d:ℕ) (hd:2≤d) (le:d≤3) (r:T) (nr:d=3 ∨ r≠0) :
      gap 2 d r z (put i (H.A i).val)=0:=by
    have g:=B.cost H h flat act f o hd le nr
    rw [p.2.2.1,p.2.2.2] at g
    omega
  have first (r:T) (nr:r≠0) : load 2 1 r z (put i (H.A i).val)<3:=by
    have g:core (frequent H) (single H) i r=2:=by
      rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) r nr with rfl|rfl
      · exact p.2.2.1
      exact p.2.2.2
    exact lt_of_eq_of_lt (direct H h flat (i:=i) (j:=H.A i) nr (by rw [f];exact (by decide:0<2).trans_eq g.symm))
      (by rw [f];exact g.trans_lt (by decide))
  let U:=z (put i (H.A i).val)
  have b:Shared z (frequent H i) 2 U:=fun l t w=>(low_two h.lip flat i (H.A i) l t).mpr w
  have m:=hold h.lip flat b (by decide) (H.diff i) (H.same i) f first
  obtain ⟨a,c⟩:=law_test _ _ _ (fun r nr=>law_of H h flat b (by decide) (.inr nr) p m
    (no 2 le_rfl (by decide) r (.inr nr)))
  have d:Shared z (frequent H i) 3 U:=by
    intro l t w
    have eq:readAt z 2 U l t=readAt z 2 U i (H.A i):=by
      rcases (by decide:∀l i:T,l=i ∨ l=i+1 ∨ l=i-1) l i with rfl|rfl|rfl
      · rcases H.abc l t with rfl|rfl|rfl
        · rfl
        · exact m
        exact False.elim (H.rare _ w.symm)
      · rw [p.1] at w
        rcases H.abc (i+1) t with rfl|rfl|rfl
        · exact False.elim (H.rare _ w)
        · exact False.elim (H.rare _ ((H.same _).symm.trans w))
        exact a
      rw [p.2.1] at w
      rcases H.abc (i-1) t with rfl|rfl|rfl
      · exact False.elim (H.rare _ w)
      · exact False.elim (H.rare _ ((H.same _).symm.trans w))
      exact c
    have V:=(shared_match h.lip flat b (by decide) f l t 0).mpr ⟨w,by simpa using eq⟩
    rw [matchAt,show 0+1+2=3 by decide] at V
    simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul] at V
    simpa using Int.modEq_iff_dvd.mp V.symm
  have n:=hold h.lip flat d (by decide) (H.diff i) (H.same i) f (lim _ (put_lt i (val_lt _)))
  exact law_end _ _ _ (fun r=>law_of H h flat d (by decide) (.inl rfl) p n
    (no 3 (by decide) le_rfl r (.inl rfl)))

#print axioms Tight.endgame

end Torus.Pencil.Trio
