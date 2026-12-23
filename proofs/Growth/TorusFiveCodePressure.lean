import TorusFiveCodeAlone
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def pressed (z:ℕ→ℤ) (i:T) :=
  ∀ x<3^1,∀d:ℕ,2≤d→d≤3→∀r:T,d=3 ∨ r≠0→
    3+gap 2 d r z (put i x) ≤ load 2 1 (1:T) z (put i x) + load 2 1 (2:T) z (put i x)

theorem low_clear (hz:Lip 3 z) (flat:¬Active (root 3 z)) (nr:r≠0) (i:T) (x a:ℕ) :
    load (a+1) 0 r z (put i x)=3*load a 0 r (child z i) x := by
  have E:rays (root 3 z) i r=∅:=by
    apply eq_empty_of_forall_notMem
    intro l w
    have g:root 3 z l=root 3 z i:=Classical.byContradiction fun v=>flat ⟨l,i,v⟩
    simp [rays] at w
    unfold shear at w
    exact mul_ne_zero nr (sub_ne_zero.mpr w.1) (by linear_combination g-w.2)
  rw [unit_step hz,E]
  simp

theorem funded.pressure (B:funded z) (h:Feasible 3 3 7 z) (flat:¬Active (root 3 z))
    (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) :
    pressed (child z i) j := by
  intro x hx d hd le r nr
  have Q (s:T) (ns:s≠0) :load 3 1 s z (put i (put j x))=3*load 2 1 s (child z i) (put j x):=by
    rw [load_step h.lip,scale_cross h.lip flat,B.alone h flat act tj same ns,zero_mul,zero_add]
  have g:=B _ (put_lt i (put_lt j hx)) d hd le r nr
  have v:=gap_branch h.lip i 2 d (put j x) r
  obtain ⟨s,w⟩:=(h.restrict i).slot act tj same
  have k:=w x hx
  have L:=(k.branch h).2.1
  have a:=load_any (d:=0) (r:=(1:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  have b:=load_any (d:=0) (r:=(2:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  rw [early,Q 1 (by decide),Q 2 (by decide)] at g
  norm_num at L a b v
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s k.1 with rfl|rfl <;> omega

#print axioms funded.pressure

end Torus.Pencil.Trio
