import TorusFiveCodeEnd
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def early (a:ℕ) (z:ℕ→ℤ) (x:ℕ) : ℕ := load a 0 (1:T) z x + load a 0 (2:T) z x +
  load a 1 (1:T) z x + load a 1 (2:T) z x

def funded (z:ℕ→ℤ) := ∀x<3^3,∀d:ℕ,2≤d→d≤3→∀r:T,d=3 ∨ r≠0→
    18 + gap 3 d r z x ≤ early 3 z x

def balanced (z:ℕ→ℤ) := ∀x<3^3,∀d:ℕ,2≤d→d≤3→∀r:T,d=3 ∨ r≠0→
  ∀s:T,s≠0→(d=2→s≠r)→18 + gap 3 d r z x + (9-load 3 2 s z x) ≤ early 3 z x

theorem seven_charges (h:Feasible 3 4 9 z) (hx:x<3^4)
    (nr:r≠0) (v:load 4 0 r z x=0) (hd:2≤d) (le:d≤3) (ns:d=3 ∨ s≠0)
    (nt:t≠0) (apart:d=2→t≠s) :
    54 + gap 4 (d+1) s z x + (27-load 4 3 t z x) ≤ load 4 1 (1:T) z x + load 4 1 (2:T) z x +
      load 4 2 (1:T) z x + load 4 2 (2:T) z x := by
  let S:Finset (ℕ×T):={(0,r),(1,1),(1,2),(2,1),(2,2),(3,t),(d+1,s)}
  have sub:S⊆Allowed 3 (4+1):=by
    simp only [S,insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl nr⟩,⟨by decide,.inl (by decide)⟩,⟨by decide,.inl (by decide)⟩,
      ⟨by decide,.inl (by decide)⟩,⟨by decide,.inl (by decide)⟩,
      ⟨by decide,.inl nt⟩,by omega,ns.symm.imp_right (by omega)⟩
  have P:=(sum_le_sum_of_subset_of_nonneg (f:=freePart 0 z x) sub
    (fun _ _ _=>Nat.zero_le _)).trans (totalBound (a:=0) h hx)
  have g:=gapBound (a:=0) h x (w:=(d+1,s)) (sub (by simp [S]))
  have nd:2≠d+1:=by omega
  have n1:d≠0:=by omega
  have nv:(1:T)≠2:=by decide
  have U:(3,t)≠(d+1,s):=fun w=>apart (by have:=congrArg Prod.fst w;dsimp at this;omega) (congrArg Prod.snd w)
  unfold S at P
  rw [sum_insert (by simp),sum_insert (by simp [n1,nv]),sum_insert (by simp [n1]),
    sum_insert (by simp [nd,nv]),sum_insert (by simp [nd]),sum_insert (by rw [mem_singleton];exact U),sum_singleton] at P
  norm_num [freePart] at P g
  omega

#print axioms seven_charges

end Torus.Pencil.Trio
