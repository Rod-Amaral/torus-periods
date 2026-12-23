import TorusFiveShadeTree
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem first_sparse (h:Feasible 3 (a+d+4) (2*(a+d+4)+1) z)
    (B:Prefix 3 (a+d+4) (d+1) z) :
    ∃ c:ℤ,8*3^(a+d+2) ≤ ((range (3^(a+d+4))).filter
      (fun x=>z x≡c [ZMOD (3:ℤ)^(d+2)])).card := by
  obtain ⟨f,v⟩:=B.tint
  have g:Below 3 (a+d+4) (2*(a+d+4)+1) z (a+d+4) (a+d+4+5+(a+d)) z:=by
    rw [show a+d+4+5+(a+d)=2*(a+d+4)+1 by omega]
    exact .start
  have live:¬Quiet 3 (a+d+4) z:=not_quiet (a:=a+d+2) (by decide) ⟨h.lip,h.free⟩
  obtain ⟨c,m⟩:=shade h le_rfl g (by omega) live B v (fun _ hx=>initial h hx)
  obtain ⟨l,u⟩:=m.vote
  rw [show a+2+d=a+d+2 by omega,show a+d+2+2=a+d+4 from rfl] at l u
  obtain ⟨y,hy,e⟩:=u.many.present
  refine ⟨z y,le_trans l ?_⟩
  apply card_le_card
  intro x hx
  obtain ⟨hx,ex⟩:=mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,Int.modEq_iff_dvd.mpr
    ((v.diff (mem_range.mp hx) hy).mp (ex.trans e.symm))⟩

theorem eight_ninths (h:Feasible 3 (a+6) (2*(a+6)+1) z) :
    ∃ c:ℤ,8*3^(a+4) ≤ ((range (3^(a+6))).filter (fun x=>z x≡c [ZMOD 27])).card := by
  exact first_sparse (a:=a+1) (d:=1) h (nine_all h)

theorem sparse_729 (h:Feasible 3 6 13 z) :
    ∃ c:ℤ,648 ≤ ((range 729).filter (fun x=>z x≡c [ZMOD 27])).card :=
  eight_ninths (a:=0) h

#print axioms first_sparse
#print axioms eight_ninths
#print axioms sparse_729

end Torus.Pencil.Trio.Deeper
