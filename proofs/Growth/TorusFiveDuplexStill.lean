import TorusFiveDuplexUnified
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem quiet_mark : ∀u v w:T,(∀r:T,r≠0→col2 u u v v w r≤1)→u=w ∧ v=w:=by decide

theorem five_still (H:Label z) (h:Feasible 3 2 (n+6) z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) (b:Both 0 z)
    (low:∀l j:T,color z l j=frequent H i→∀r:T,r≠0→load 2 2 r z (put l j.val)≤1) :
    Shared z (frequent H i) 3 (z (put (i-1) (H.C (i-1)).val)):=by
  let U:=z (put (i-1) (H.C (i-1)).val)
  have hd:2≤(2:ℕ):=le_rfl
  have B:Shared z (frequent H i) 2 U:=fun l j w=>
    (low_two h.lip flat (i-1) (H.C (i-1)) l j).mpr (w.trans p.2.1)
  have ab:=hold h.lip flat B hd (H.diff i) (H.same i) rfl
    (fun r nr=>b r nr _ (put_lt i (val_lt _)))
  have cd:=hold h.lip flat B hd (H.diff (i+1)) ((H.same (i+1)).trans p.1.symm) p.1.symm
    (fun r nr=>b r nr _ (put_lt (i+1) (val_lt _)))
  have v:∀i:T,i-1-1=i+1:=by decide
  obtain ⟨a,c⟩:=quiet_mark (readAt z 2 U i (H.A i)) (readAt z 2 U (i+1) (H.A (i+1)))
    (readAt z 2 U (i-1) (H.C (i-1))) (by
      intro r nr
      have g:=low (i-1) (H.C (i-1)) p.2.1.symm r nr
      rw [load_step h.lip,deep_third h.lip flat B hd (i:=i-1) (j:=H.C (i-1)) p.2.1.symm,
        sub_add_cancel,v i,H.deep_pair,p.1,H.deep_pair,ab,cd] at g
      exact le_trans (Nat.le_add_right _ _) g)
  have u:=ab.trans a
  have d:=cd.trans c
  intro l j w
  have eq:readAt z 2 U l j=readAt z 2 U (i-1) (H.C (i-1)):=by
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
  rw [matchAt,show 0+1+(2:ℕ)=2+1 by omega] at V
  simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul] at V
  simpa using Int.modEq_iff_dvd.mp V.symm


#print axioms five_still

end Torus.Pencil.Trio.Deeper
