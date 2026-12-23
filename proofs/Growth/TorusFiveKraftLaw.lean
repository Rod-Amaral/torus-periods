import TorusFiveKraftDeal
namespace Torus.Pencil.Coding
open Finset Torus.Tree Torus.Square
variable {p a n A N : ℕ} [Fact p.Prime] {z Z : ℕ → ℤ}

def Law (a:ℕ) (z:ℕ→ℤ) (g:ℕ→ℕ→ℕ) :=
   (∑x∈range (3^(a+1)),g (load (a+1) 0 (1:F) z x) (load (a+1) 0 (2:F) z x))=
       3^a*(g (3^a) 0+g 0 (3^a)+g (3^a) (3^a))

theorem active_law (h:Feasible 3 (a+1) n z) (act:Active (root 3 z)) (g:ℕ→ℕ→ℕ):
    Law a z g:=by
  unfold Law
  rw [sum_digits 3 a]
  have E:=total h act (fun u v=>g (u*3^a) (v*3^a))
  simp only [one_mul,zero_mul] at E
  rw [←E,mul_sum]
  apply sum_congr rfl
  intro i _
  have q:=no_second h.lip h.free act i
  conv_rhs=>lhs;rw [←card_range (3^a)]
  rw [←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro x hx
  rw [unit_step h.lip,unit_step h.lip,q _ (mem_range.mp hx) 1 (by decide),
      q _ (mem_range.mp hx) 2 (by decide),mul_zero,add_zero,add_zero]

theorem law (h:Feasible 3 A N Z) (le:N≤2*A+1)
    (u:Below 3 A N Z (a+1) n z) (live:¬Quiet 3 (a+1) z) (g:ℕ→ℕ→ℕ):
    Law a z g:=by
  induction a generalizing n z g with
  | zero=>
    have act:Active (root 3 z):=Classical.byContradiction
      (fun flat=>live (all_quiet (u.valid h).lip flat (fun _=>zero_quiet 3 _)))
    exact active_law (u.valid h) act g
  | succ a ih=>
    have H:=u.valid h
    by_cases act:Active (root 3 z)
    · exact active_law H act g
    cases n with
    | zero=>have:=H.high_odd (by decide);omega
    | succ n=>
      unfold Law
      rw [sum_digits 3 (a+1)]
      have L (i:F) : (∑ x∈range (3^(a+1)),g (load (a+2) 0 (1:F) z (put i x))
          (load (a+2) 0 (2:F) z (put i x))) =
          3^a*(g (3^(a+1)) 0+g 0 (3^(a+1))+g (3^(a+1)) (3^(a+1))):=by
        have E:=ih (u.branch i) (u.no_exit (by decide) h le live act i) (fun b c=>g (3*b) (3*c))
        unfold Law at E
        simp only [unit_step H.lip,null_ray act i 1 (by decide),null_ray act i 2 (by decide),
          zero_mul,zero_add,pow_succ' 3 a]
        simpa only [mul_zero,pow_succ' 3 a] using E
      simp only [L,sum_const,card_univ,ZMod.card,smul_eq_mul]
      ring

theorem distribution (h:Feasible 3 (a+2) (2*(a+2)+1) z) (g:ℕ→ℕ→ℕ):
    Law (a+1) z g:=
  law h le_rfl .start (not_quiet (by decide) ⟨h.lip,h.free⟩) g

#print axioms distribution

end Torus.Pencil.Coding
