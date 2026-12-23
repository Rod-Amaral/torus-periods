import TorusFiveArborDescend
import TorusFiveKraftMark
import TorusFivePeakDown
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

variable {C:Policy p}

/-- An unmarked input path from a graph at height exponent twice
the original width exponent plus one. The horizon b stays fixed. -/
structure Site (p a b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (C:Policy p) : Prop where
  odd : 2<p
  state : Account p a b p z C
  live : ¬Quiet p a z
  source : ∃ Z, Feasible p b (2*b+1) Z ∧ Below p b (2*b+1) Z a (a+b+1) z

theorem initialSite (odd:2<p) (h:Feasible p (a+2) (2*(a+2)+1) z) :
    Site p (a+2) (a+2) z (bank p (a+2)):=by
  have E:a+2+(a+2)+1=2*(a+2)+1:=by omega
  refine ⟨odd,start (by omega) (by rwa [E]) ?_,not_quiet odd ⟨h.lip,h.free⟩,
    z,h,by rw [E];exact .start⟩
  rw [Nat.add_mul,one_mul]
  omega

theorem Site.ok (s:Site p a b z C) : Feasible p a (a+b+1) z:=by
  obtain ⟨_,H,u⟩:=s.source
  exact u.valid H

theorem Site.single (s:Site p (a+1) b z C) (x:ℕ): Coding.marks p (a+1) z x=1:=by
  obtain ⟨_,H,u⟩:=s.source
  exact Coding.once s.odd H le_rfl u s.live x

theorem Site.step (s:Site p (a+2) b z C) (flat:¬Active (root p z)) (i:ZMod p):
    Site p (a+1) b (child z i) (next (a+1) z C i):=by
  obtain ⟨Z,H,u⟩:=s.source
  refine ⟨s.odd,s.state.descend s.ok.lip (by omega) i,
    u.no_exit s.odd H le_rfl s.live flat i,Z,H,?_⟩
  rw [show a+2+b+1=a+1+b+1+1 by omega] at u
  exact u.branch i

#print axioms initialSite
#print axioms Site.single
#print axioms Site.step

end Torus.Pencil.Arbor
