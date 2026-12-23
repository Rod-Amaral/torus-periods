import TorusFiveDuplexEnd
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

def Bill (a n k:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+6),∀r:T,r≠0→load (a+6) 0 r z x=0→
    ∀d:ℕ,2≤d→d≤n+3→∀s:T,d=n+3 ∨ s≠0→
    ∀t:T,t≠0→2*3^(a+5) + gap (a+6) (d+1) s z x + (if d=2 then 0 else gap (a+6) 3 t z x) ≤ load (a+6) 1 (1:T) z x + load (a+6) 1 (2:T) z x +
      load (a+6) 2 (1:T) z x + load (a+6) 2 (2:T) z x + k*3^(a+3)

theorem bill_start (h:Feasible 3 (a+6) (2*(a+6)+1) z) : Bill a (a+2) 0 z := by
  intro x hx r nr w d hd le s ns t nt
  by_cases eq:d=2
  · rw [ite_eq_left eq,add_zero,zero_mul,add_zero]
    exact invoice_start h x hx r nr w d hd le s ns
  rw [ite_eq_right eq]
  have v:=gapBound (a:=a+2) h x (w:=(3,t))
    (allowed_iff.mpr ⟨by omega,.inl nt⟩)
  dsimp only at v
  have g:=seven (a:=a+2) h hx nr w hd le ns nt (fun he=>False.elim (eq he))
  have f:=gapBound (a:=a+2) h x (w:=(d+1,s))
    (allowed_iff.mpr ⟨by omega,ns.symm.imp_right (by omega)⟩)
  dsimp only at f
  rw [show a+2+4=a+6 from rfl,show a+2+3=a+5 from rfl] at g
  rw [show a+2+4=a+6 from rfl] at f v
  change gap (a+6) 3 t z x ≤ 3^(a+5) - load (a+6) 3 t z x at v
  omega

theorem Bill.move {k:ℕ} (u:Bill (a+1) n k z) (hz:Lip 3 z)
    (B:Prefix 3 (a+7) 2 z) (i:T) {b:ℕ}
    (ext:∀x<3^(a+6),cross (a+6) 2 1 z i x+cross (a+6) 2 2 z i x≤b*3^(a+4)) :
    Bill a n (k+b) (child z i) := by
  intro x hx r nr e d hd le s ns t nt
  have w:load (a+7) 0 r z (put i x)=0:=by
    rw [in_prefix hz (B.lower (by decide:0+1≤2)) i hx nr,e,mul_zero]
  have g:=u _ (put_lt i hx) r nr w d hd le s ns t nt
  have L:=B.lower (by decide:1+1≤2)
  rw [show a+1+6=a+7 from rfl,show a+1+5=a+6 from rfl,
    in_prefix hz L i hx (by decide:(1:T)≠0),in_prefix hz L i hx (by decide:(2:T)≠0),
    load_step hz (d:=2),load_step hz (d:=2),
    pow_succ' 3 (a+5)] at g
  have f:=gap_branch hz i (a+6) (d+1) x s
  have R:=gap_branch hz i (a+6) 3 x t
  rw [show a+6+1=a+7 from rfl] at f R
  have E:=ext x hx
  rw [show a+1+3=a+4 from rfl,pow_succ' 3 (a+3),mul_left_comm k 3] at g
  rw [pow_succ' 3 (a+3),mul_left_comm b 3] at E
  rw [add_mul]
  split_ifs at g ⊢ <;>omega


#print axioms bill_start
#print axioms Bill.move

end Torus.Pencil.Trio.Deeper
