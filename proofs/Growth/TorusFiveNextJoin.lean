import TorusFiveNextVote
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem twin_vote (h:Feasible 3 (a+4) (2*(a+4)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z l))) (tj:t≠j) (same:color z l t=color z l j) (il:i≠l)
    (bi:Prefix 3 (a+3) d (child z i)) (hd:d≤a+2) :
    z (put i 0)≡z (put l (put j 0)) [ZMOD (3:ℤ)^(d+1)] := by
  have b:¬Quiet 3 (a+4) z:=not_quiet (a:=a+2) (by decide) ⟨h.lip,h.free⟩
  have w:=Below.no_exit (by decide) h le_rfl .start b flat i
  induction d with
  | zero=>
    rw [pow_one,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,residue h.lip,residue h.lip]
    exact Classical.byContradiction fun g=>flat ⟨_,_,g⟩
  | succ d ih=>
    refine h.match_large w (by omega) bi (S:={j,t}) (by simp [tj.symm]) ?_
      il.symm (ih (bi.lower (Nat.le_succ d)) (by omega))
    intro k hk u hu
    simp only [mem_insert,mem_singleton] at hk
    exact (twin_share h flat y tj same k hk hu).of_dvd (pow_dvd_pow _ (by omega))

theorem third_consensus (h:Feasible 3 (a+5) (2*(a+5)+1) z) (flat:¬Active (root 3 z))
    (y:Active (root 3 (child z i))) :
    ∃v:T,∃c:ℤ,∀l j:T,(l,j)≠(i,v)→∀x<3^(a+3),
      z (put l (put j x))≡c [ZMOD 27] := by
  obtain ⟨j,t,tj,e⟩:=(h.restrict i).duplicate (by decide)
  obtain ⟨v,_,_,w⟩:=unused tj
  refine ⟨v,z (put i (put j 0)),?_⟩
  intro l k g x hx
  change _≡_ [ZMOD (3:ℤ)^(2+1)]
  by_cases li:l=i
  · subst l
    exact (twin_share (a:=a+1) h flat y tj e k (w k (fun t=>g (by rw [t]))) hx).of_dvd
      (pow_dvd_pow _ (by omega))
  have p:=neighbor_fixed h flat y li
  exact (p.mod_put h.lip (put_lt k hx) (Nat.pow_pos (prime 3).pos)).trans
    (twin_vote (a:=a+1) h flat y tj e li p (by omega))

#print axioms twin_vote
#print axioms third_consensus

end Torus.Pencil.Trio
