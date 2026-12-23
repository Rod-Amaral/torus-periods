import TorusFiveArborOrbitRayGoldFree
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

open Ridge.Rivulet
variable (f:Frame q) {x y:Pt q}

def Frame.orbit (f:Frame q) (x:Pt q):Set (Pt q):=Set.range (fun j=>f.apply j x)

theorem Frame.member (x:Pt q):x∈f.orbit x:=⟨0,f.unit x⟩

theorem Frame.closed (i:I) (H:y∈f.orbit x):f.apply (generator i) y∈f.orbit x:=by
  obtain ⟨j,rfl⟩:=H
  exact ⟨step i j,(f.generate i j x).symm⟩

theorem Frame.relation {j:J} (x:Pt q) (_H:j≠0):
    f.apply (generator (back j)) (f.apply (step (back j) j) x)=f.apply j x:=by
  rw [f.generate,round_trip]

theorem Frame.subset (H:y∈f.orbit x):f.orbit y⊆f.orbit x:=by
  rintro _ ⟨j,rfl⟩
  change f.apply j y∈f.orbit x
  induction j using WellFounded.induction (measure depth).wf with
  | h j ih=>
    by_cases D:j=0
    · rw [D,f.unit];exact H
    rw [←f.relation y D]
    exact f.closed _ (ih _ (closer j D))

theorem Frame.neighbor (i:I) (x:Pt q):f.orbit (f.apply (generator i) x)=f.orbit x:=by
  apply Set.Subset.antisymm (f.subset (f.closed i (f.member x)))
  apply f.subset
  have E:=f.closed i (f.member (f.apply (generator i) x))
  rw [f.generate,show step i (generator i)=0 by rw [←first_edge i,round_trip],f.unit] at E
  exact E

theorem Frame.equal (H:y∈f.orbit x):f.orbit y=f.orbit x:=by
  obtain ⟨j,rfl⟩:=H
  change f.orbit (f.apply j x)=f.orbit x
  induction j using WellFounded.induction (measure depth).wf with
  | h j ih=>
    by_cases D:j=0
    · rw [D,f.unit]
    rw [←f.relation x D,f.neighbor]
    exact ih _ (closer j D)

noncomputable def chief (S:Set (Pt q)) (H:S.Nonempty):Pt q:=
  if none∈S then none else Classical.choose H

noncomputable def Frame.base (f:Frame q) (x:Pt q):Pt q:=
  chief (f.orbit x) ⟨x,f.member x⟩

theorem Frame.base_none:f.base none=none:=by
  simp [Frame.base,chief,f.member]

theorem Frame.base_near (i:I) (x:Pt q):f.base (f.apply (generator i) x)=f.base x:=by
  unfold Frame.base
  congr 1
  exact f.neighbor i x

theorem Frame.base_orbit (x:Pt q):f.orbit (f.base x)=f.orbit x:=by
  apply f.equal
  unfold Frame.base chief
  split_ifs with H
  · exact H
  exact Classical.choose_spec (show (f.orbit x).Nonempty from ⟨x,f.member x⟩)

theorem Frame.represent (x:Pt q):∃j:J,f.apply j (f.base x)=x:=by
  change x∈f.orbit (f.base x)
  rw [f.base_orbit]
  exact f.member x

end Torus.Duplex.Gold
