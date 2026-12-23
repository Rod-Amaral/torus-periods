import TorusFivePinTree
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

theorem critical_narrow (h:Feasible 3 (a+d+6) (2*(a+d+6)+1) z)
    (B:Prefix 3 (a+d+6) (d+2) z) (v:Tint 3 (a+d+6) (d+2) z f) :
    ∃ c:T,narrowTree (a+3) d f c := by
  have g:Below 3 (a+d+6) (2*(a+d+6)+1) z (a+d+6) (a+d+6+5+(a+d+2)) z:=by
    rw [show a+d+6+5+(a+d+2)=2*(a+d+6)+1 by omega]
    exact .start
  have live:¬Quiet 3 (a+d+6) z:=not_quiet (a:=a+d+4) (by decide) ⟨h.lip,h.free⟩
  have w:Leftover (a+d+2) (a+d+6) z:=fun _ hx=>initial h hx
  have g' := g
  have live' := live
  have w' := w
  have B' := B
  have v' := v
  have C:∃ c:T,sparseTree (a+3) (d+1) f c:=by
    have e:a+d+2=a+1+(d+1):=by omega
    rw [show a+d+6=a+1+(d+1)+4 by omega,e] at g' w'
    rw [show a+d+6=a+1+(d+1)+4 by omega] at live' B' v' h
    exact shade (a:=a+1) (d:=d+1) h le_rfl g' (by omega) live' B' v' w'
  obtain ⟨c,m⟩:=C
  exact ⟨c,trim (a:=a) (d:=d) (n:=a+d+2) h le_rfl g live B v w (invoice_start h) m⟩

theorem first_narrow (h:Feasible 3 (a+d+6) (2*(a+d+6)+1) z)
    (B:Prefix 3 (a+d+6) (d+2) z) :
    ∃ c:ℤ,26*3^(a+d+3) ≤ ((range (3^(a+d+6))).filter
      (fun x=>z x≡c [ZMOD (3:ℤ)^(d+3)])).card := by
  obtain ⟨f,v⟩:=B.tint
  obtain ⟨c,m⟩:=critical_narrow (a:=a) (d:=d) h B v
  have l:=m.many
  rw [show a+3+d=a+d+3 by omega,show a+d+3+3=a+d+6 from rfl] at l
  have p:0<groupSize 3 (a+d+6) f c:=lt_of_lt_of_le (by positivity) l
  obtain ⟨y,hy⟩:=card_pos.mp p
  obtain ⟨hy,e⟩:=mem_filter.mp hy
  refine ⟨z y,le_trans l ?_⟩
  apply card_le_card
  intro x hx
  obtain ⟨hx,ex⟩:=mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,Int.modEq_iff_dvd.mpr
    ((v.diff (mem_range.mp hx) (mem_range.mp hy)).mp (ex.trans e.symm))⟩

theorem third_trit (h:Feasible 3 (a+6) (2*(a+6)+1) z) :
    ∃ c:ℤ,26*3^(a+3) ≤ ((range (3^(a+6))).filter (fun x=>z x≡c [ZMOD 27])).card := by
  exact first_narrow (a:=a) (d:=0) h (nine_all h)

theorem narrow_729 (h:Feasible 3 6 13 z) :
    ∃ c:ℤ,702 ≤ ((range 729).filter (fun x=>z x≡c [ZMOD 27])).card :=
  third_trit (a:=0) h

#print axioms critical_narrow
#print axioms first_narrow
#print axioms third_trit
#print axioms narrow_729

end Torus.Pencil.Trio.Deeper
