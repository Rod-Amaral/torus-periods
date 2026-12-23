import TorusFiveArborPlusInk
namespace Torus.Duplex.Partial
open Digits Ovals Finset
variable {p a b k t n u v w : ℕ}

variable {i j l:Id u v} {e:Pre u w b} {g:Slot v w}

theorem avoid (L:Flat 3 (3^(b+1):ℕ) (ink e g i) (ink e g j) (ink e g l))
    (ij:i≠j) (il:i≠l) (jl:j≠l) : mark i≠mark j := by
  intro E
  obtain ⟨H,D⟩:=test L E ij
  have B:col i≠col j:=fun G=>ij (unique E G)
  rcases i with ⟨x,r⟩|⟨x,r⟩ <;> rcases j with ⟨y,s⟩|⟨y,s⟩ <;>
    rcases l with ⟨z,t⟩|⟨z,t⟩ <;> simp [mark,first] at E H
  · subst y z
    exact single r s t B (fun g=>il (by rw [g])) (fun g=>jl (by rw [g])) D
  subst y
  have h:(g x).2=(g z).2:=on_pair (row r) (row s) (row t) _ _ B D
  have h':x=z:=g.injective (Prod.ext H h)
  subst z
  have rs:r≠s:=by intro he;apply ij;rw [he]
  have rt:r≠t:=by intro he;apply il;rw [he]
  have st:s≠t:=by intro he;apply jl;rw [he]
  omega

theorem clear (L:Line 3 (3^(b+1)) (ink e g i) (ink e g j) (ink e g l))
    (ij:i≠j) (il:i≠l) (jl:j≠l) : mark i≠mark j ∧ mark i≠mark l ∧ mark j≠mark l := by
  have F:=flat L
  exact ⟨avoid F ij il jl,(avoid F.rotate.rotate il.symm jl.symm ij).symm,
    avoid F.rotate jl ij.symm il.symm⟩
end Torus.Duplex.Partial
