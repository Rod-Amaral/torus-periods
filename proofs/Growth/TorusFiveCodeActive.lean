import TorusFiveCodeMatch
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem funded.mod_three (h:Feasible 3 3 7 z) (flat:¬Active (root 3 z))
    (B:Prefix 3 3 2 z) (F:funded z) (i:T) : ragged z i := by
  intro x hx s _
  obtain ⟨j,y,hy,rfl⟩:=breakdown hx
  obtain ⟨k,rfl⟩:∃k:T,y=k.val:=⟨↑y,(ZMod.val_natCast_of_lt hy).symm⟩
  have E (l:T) (ne:l≠i):
      let g:=∑ y∈range (3^2),if l≠i ∧ matchAt 3 2 0 s ((put l y:ℤ)-put i (put j k.val))
        (z (put l y)-z (put i (put j k.val))) then 1 else 0
      g=1 ∨ g=4:=by
    obtain ⟨H⟩:=label_exists (h.restrict l) (twolive h flat (F.flat_all h flat) l)
    have m:=(F.tight h.lip flat B l).shape H (h.restrict l) (F.flat_all h flat l)
      (twolive h flat (F.flat_all h flat) l)
    have a:=m.1 (color (child z i) j k+s*(l-i))
    rw [←H.size_color] at a
    dsimp only
    rw [sum_digits 3 1]
    simp_rw [sum_digits 3 0]
    simp only [pow_zero,sum_range_one,put_zero,ne,ne_eq,not_false_eq_true,true_and,
      match_three h.lip flat B]
    exact a
  obtain ⟨l,s',li,si,sl⟩:∃l s:T,l≠i ∧ s≠i ∧ s≠l:=(by decide:∀i:T,∃l s:T,l≠i ∧ s≠i ∧ s≠l) i
  rw [cross,three i l s' li.symm si.symm sl.symm,sum_insert (by simp [li.symm,si.symm]),
    sum_insert (by simp [sl.symm]),sum_singleton]
  have z0:(∑ y∈range (3^2),if i≠i ∧ matchAt 3 2 0 s ((put i y:ℤ)-put i (put j k.val))
    (z (put i y)-z (put i (put j k.val))) then 1 else 0)=0:=by simp
  rw [z0,zero_add]
  have u:=E l li
  have v:=E s' si
  dsimp only at u v
  omega

theorem no_first_trit (h:Feasible 3 4 9 z) : ¬Active (root 3 z) := by
  intro act
  obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
  have w:Twice z i l:=⟨h,act,li,e⟩
  have b:=w.fund.flat_all w.base w.flat
  exact (w.fund.mod_three w.base w.flat w.stable 0).impossible w.bal w.base w.flat w.stable
    (b 0) (twolive w.base w.flat b 0)

theorem first_81 (h:Feasible 3 4 9 z) :
    ∃i j:T,∃v:ℤ,∀l t:T,(l,t)≠(i,j)→∀x:ℕ,z (put l (put t x))≡v [ZMOD 9] :=
  wide_residues (a:=0) h (no_first_trit h)

#print axioms no_first_trit
#print axioms first_81

end Torus.Pencil.Trio
