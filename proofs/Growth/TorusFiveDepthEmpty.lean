import TorusFiveDepthTight
import TorusFiveDepthLock
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem fork_empty (H:Label z) (h:Feasible 3 2 (n+6) z)
    (flat:¬Active (root 3 z)) (no:∀r:T,r≠0→gap 2 2 r z (put i (H.A i).val)=0)
    (lim:∀ x<3^2,∀r:T,r≠0→load 2 2 r z x<3) (p:forkRow (frequent H) (single H) i) :
    ∀r:T,r≠0→load 2 2 r z (put i (H.A i).val)=0 := by
  have f:color z i (H.A i)=frequent H i:=rfl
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
    (no r nr))

  intro r nr
  have E:cross 1 2 r z i (H.A i).val=0:=by
    have d:=deep_third h.lip flat b (by decide) f r
    rw [p.1,H.deep_single,←p.1,p.2.1,H.deep_single] at d
    rw [d,a,c]
    simp [oneIf,nr,sub_eq_add_neg]
  have L:=lim _ (put_lt i (val_lt (H.A i))) r nr
  rw [load_step h.lip,E] at L ⊢
  omega

theorem fork_early (H:Label z) (h:Feasible 3 2 (n+6) z)
    (flat:¬Active (root 3 z)) (act:Active (root 3 (child z i)))
    (p:forkRow (frequent H) (single H) i) : early 2 z (put i (H.A i).val)≤7 := by
  obtain ⟨s,w⟩:=(h.restrict i).slot act (H.diff i) (H.same i)
  have f:color z i (H.A i)=frequent H i:=rfl
  have E:=((w 0 (by decide)).branch h).2.1
  have u:=direct H h flat (i:=i) (j:=H.A i) (r:=1) (by decide) (by rw [f];exact (by decide:0<2).trans_eq p.2.2.1.symm)
  have v:=direct H h flat (i:=i) (j:=H.A i) (r:=2) (by decide) (by rw [f];exact (by decide:0<2).trans_eq p.2.2.2.symm)
  have A:=load_any (d:=0) (r:=(1:T)) h.free (put_lt i (val_lt (H.A i))) (by decide)
  have C:=load_any (d:=0) (r:=(2:T)) h.free (put_lt i (val_lt (H.A i))) (by decide)
  rw [early,u,v,f,←show core (frequent H) (single H) i 1=ray (frequent H) (single H) i (frequent H i) 1 from rfl,
    ←show core (frequent H) (single H) i 2=ray (frequent H) (single H) i (frequent H i) 2 from rfl,
    p.2.2.1,p.2.2.2]
  norm_num [put_zero] at A C E
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s (w 0 (by decide)).1 with rfl|rfl <;> omega
#print axioms fork_empty
#print axioms fork_early

end Torus.Pencil.Trio.Deeper
