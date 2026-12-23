import TorusFiveNextCells
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


structure Margin (a n:ℕ) (z:ℕ→ℤ) (s:T) : Prop where
  ok:Feasible 3 (a+2) (n+2) z
  flat:¬Active (root 3 z)
  live:∀i:T,¬Quiet 3 (a+1) (child z i)
  ne:s≠0
  cap:∀x:ℕ,x<3^(a+2)→load (a+2) 1 s z x ≤ 2*3^a

theorem Margin.bound (h:Margin a n z s) {k:ℕ}
    (ub:∀x:ℕ,x<3^(a+2)→load (a+2) 1 r z x ≤ k*3^a) (i j:T) :
    cross 1 1 r z i j.val ≤ k ∧
    (¬Active (root 3 (child z i)) → 2*cross 1 1 r z i j.val+3 ≤ 2*k) := by
  have pos:=Nat.pow_pos (by decide:0<3) (n:=a)
  have W:=put_lt j pos
  have g:=ub _ (put_lt i W)
  rw [load_step h.ok.lip,scale_cross h.ok.lip h.flat] at g
  refine ⟨Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) g) pos,?_⟩
  intro v
  have bi:=fixed_low (Lip.sub h.ok.lip i) v a
  obtain ⟨x,hx,t⟩:=(bi.dichotomy (Lip.sub h.ok.lip i) r).resolve_left (fun u=>
    h.live i (prefix_quiet (Lip.sub h.ok.lip i) bi u))
  have b:=ub _ (put_lt i hx)
  rw [load_step h.ok.lip,bi.cross_eq h.ok.lip hx W,scale_cross h.ok.lip h.flat] at b
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [add_mul,mul_assoc 2,mul_assoc 2]
  omega

#print axioms Margin.bound

end Torus.Pencil.Trio
