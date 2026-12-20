import TorusFiveAligned

/-! When the second output digit varies in every block, the same
    projection rules hold on the five-by-five array of whole rows. -/
namespace Torus.Five.Profile.Board
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Board T) {x b : K}

def allActive := ∀ x, P.active x

theorem aligned (ht : Valid T) (act : P.allActive) (s : K) (sn : s ≠ 0) (t : K) :
    Aligned (fun x => P.section1 x (s*x+t)) P.A s t :=
  ⟨Or.inl sn,fun _ => rfl,fun _ => rfl,fun x => P.second ht (act x) _⟩

theorem law (ht : Valid T) (act : P.allActive) :
    Density.regular (fun i z => (fiber (P.F i) z).card) :=
  fun s sn t => (P.aligned ht act s sn t).rules ht

theorem firm (ht : Valid T) (act : P.allActive) (x b : K) :
    (P.section1 x b).StableAt (P.A x) :=
  P.active_pair ht (act x) (y:=x+1) (by simp) (act _) b

def group (ht : Valid T) (act : P.allActive) (x b c : K) : Cluster T 2 (rep P.a+5*rep b) :=
  (P.second ht (act x) b).child (by decide) c

def B (x b : K) := (P.section1 x b).nextValue (P.A x)

theorem selected (ht : Valid T) (act : P.allActive) (x b c : K) :
    (P.group ht act x b c).fixed (P.B x b) :=
  (P.second ht (act x) b).selected (by decide) _ (P.firm ht act x b)

theorem law_group (ht : Valid T) (act : P.allActive) (b s : K) (sn : s ≠ 0) (t : K) :
    Rules (fun x => ((P.group ht act x b (s*x+t)).rows).card) := by
  have H : Aligned (fun x => P.group ht act x b (s*x+t)) (fun x => P.B x b) s t :=
    ⟨Or.inl sn,fun _ => rfl,fun _ => rfl,fun x => P.selected ht act x b (s*x+t)⟩
  exact H.rules ht

theorem restricted (ht : Valid T) (active : P.active x) (b : K) :
    Partial (fiber (P.F x) b) (Test.directions P.F x b) (P.A x) := by
  have f := P.second ht active b
  refine ⟨fun h => (Test.member.mp h).1 rfl,?_,fun i hi j hj k hk => f.clean ht hi hj hk⟩
  intro i hi j hj ij s hs
  obtain ⟨sn,y,yx,l,e⟩ := Test.member.mp hs
  have p : Cluster.Join (P.section1 x b) (P.section1 y (P.F y l)) s :=
    ⟨yx,by change P.F y l-b=s*(y-x);linear_combination e,Or.inl sn⟩
  exact f.avoids ht p ⟨l,P.rows_mem.mpr rfl⟩ hi hj ij

theorem common (ht : Valid T) (act : P.allActive)
    (rich : 3 ≤ (fiber (P.F x) b).card) :
    ∃ c, ∀ i ∈ fiber (P.F x) b, P.A x i = c := by
  have mass := Test.enough (P.clean ht) (P.law ht act) (fun u => P.different (act u) b) rich
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) rich)
  exact ⟨P.A x i,fun j hj => (P.restricted ht (act x) b).fixed mass j hj i hi⟩

#print axioms law
#print axioms law_group
#print axioms common
end Torus.Five.Profile.Board
