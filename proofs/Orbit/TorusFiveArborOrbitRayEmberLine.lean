import TorusFiveArborOrbitRayEmberOwn
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def sits (L p:Spot q):Prop:=p.2=L.1*p.1+L.2

def clear (L:Spot q):Prop:=∀v:F,¬sits L (v,v^2)

def links (p r:Spot q):Prop:=p≠r ∧ ∃L:Spot q,clear L ∧ sits L p ∧ sits L r

def row (p r s:Spot q):Prop:=
  (r.1-p.1)*(s.2-p.2)=(r.2-p.2)*(s.1-p.1)

def slopeAt (p r:Spot q):F:=(r.2-p.2)/(r.1-p.1)

def through (p r:Spot q):Spot q:=(slopeAt p r,p.2-slopeAt p r*p.1)

variable {L L':Spot q}

theorem links.flip (H:links p r):links r p:=by
  obtain ⟨E,L,A,B,C⟩:=H
  exact ⟨E.symm,L,A,C,B⟩

theorem sits.diff (A:sits L p) (B:sits L r):r.2-p.2=L.1*(r.1-p.1):=by
  unfold sits at A B
  rw [A,B]
  ring

theorem sits.distinct (A:sits L p) (B:sits L r) (D:p≠r):p.1≠r.1:=by
  intro E
  have K:=A.diff B
  rw [E,sub_self,mul_zero] at K
  exact D (Prod.ext E (sub_eq_zero.mp K).symm)

theorem links.ne (H:links p r):p.1≠r.1:=by
  obtain ⟨E,_,_,A,B⟩:=H
  exact A.distinct B E

theorem sits.equal (A:sits L p) (B:sits L r) (D:p≠r):through p r=L:=by
  have E:slopeAt p r=L.1:=(div_eq_iff (sub_ne_zero.mpr (A.distinct B D).symm)).mpr (A.diff B)
  refine Prod.ext E ?_
  change p.2-slopeAt p r*p.1=L.2
  rw [E,A]
  ring

theorem row.sits' (A:row p r s) (D:p.1≠r.1):sits (through p r) s:=by
  change s.2=slopeAt p r*s.1+(p.2-slopeAt p r*p.1)
  unfold slopeAt
  field_simp [sub_ne_zero.mpr D.symm]
  unfold row at A
  linear_combination A

theorem links.misses (H:links p r) (v:F):¬row p r (v,v^2):=by
  intro K
  obtain ⟨D,L,A,B,C⟩:=H
  have E:=K.sits' (B.distinct C D)
  rw [B.equal C D] at E
  exact A _ E

theorem row.rotate (H:row p r s):row r s p:=by
  unfold row at H ⊢
  linear_combination H

end
end Torus.Duplex.Dusk
