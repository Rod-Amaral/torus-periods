import TorusFiveTrioPay
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem full_profile (h:Feasible 3 2 5 z) (flat:¬Active (root 3 z))
    (act:∀i:T,Active (root 3 (child z i))) : Shortfall 3 1 2 5 z := by
  obtain ⟨H⟩:=label_exists h act
  rcases (H.result h flat).2 with ⟨i,u,v,w⟩|⟨i,p⟩
  · have e:color z i (H.A i)=frequent H i:=rfl
    exact pay H h (act i) e (r:=1) (s:=2) (d:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (one_gap H h flat e (by decide) u.1 v) (one_gap H h flat e (by decide) u.2 w)
  obtain ⟨l,j,r,f,e,g⟩:=pair_gap H h flat p
  have b:openRay (frequent H) (single H) l ∧
      (bigger (frequent H) (single H) l 1 ∨ bigger (frequent H) (single H) l 2) := by
    rcases f with rfl|rfl
    · exact ⟨p.2.2.1,p.2.2.2.2.1⟩
    exact ⟨p.2.2.2.1,p.2.2.2.2.2⟩
  rcases b with ⟨d,v|v⟩
  · exact pay H h (act l) e (r:=1) (by decide) (.inl rfl) le_rfl (by decide)
      (by simp) (one_gap H h flat e (by decide) d.1 v) g
  exact pay H h (act l) e (r:=2) (by decide) (.inl rfl) le_rfl (by decide)
    (by simp) (one_gap H h flat e (by decide) d.2 v) g

theorem nine (h:Feasible 3 2 5 z) : Shortfall 3 1 2 5 z := by
  by_cases act:Active (root 3 z)
  · obtain ⟨i,l,li,e⟩:=h.duplicate (by decide)
    exact (Shortfall.active h act li e ((h.restrict i).short1 (a:=0) (b:=2)
      (by decide))).weak (by decide)
  by_cases v:∃i:T,Quiet 3 1 (child z i)
  · obtain ⟨i,q⟩:=v
    have live:¬Quiet 3 2 z:=not_quiet (a:=0) (by decide) ⟨h.lip,h.free⟩
    exact (Shortfall.exit h live act q ((h.restrict i).short1 (a:=0) (b:=2)
      (by decide))).weak (by decide)
  apply full_profile h act
  exact fun i=>Classical.byContradiction (fun g=>
    v ⟨i,all_quiet (Lip.sub h.lip i) g (fun _=>zero_quiet 3 _)⟩)

#print axioms nine

end Torus.Pencil.Trio
