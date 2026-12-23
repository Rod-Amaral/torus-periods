import TorusFiveArborOrbitRaySky
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}
variable (S:Plan q d)

theorem Plan.valid (U:u∈S.H ∪ S.M) (v w:F) (D:v≠w)
    (H:(w-v)*(S.point u-v^2)=(w^2-v^2)*(u-v)):
    ¬Sync (S.line v) (S.line w) (S.mark u):=by
  rcases mem_union.mp U with T|T
  · rw [Plan.point,ite_eq_left T] at H
    rw [Plan.mark,ite_eq_left T]
    exact S.chord _ T v w D H
  rw [Plan.point,ite_eq_right (S.outer T)] at H
  rw [Plan.mark,ite_eq_right (S.outer T)]
  rcases regular v w u D H with rfl|rfl
  · exact fun E=>D (S.uniq _ T _ E.zero)
  exact fun E=>D.symm (S.uniq _ T _ E.symm.zero)

theorem Plan.touch (U:u∈S.H) (V:v∈S.M)
    (H:(v-u)*(w^2-S.tip u)=(v^2-S.tip u)*(w-u)):
    ¬Sync (S.tag u) (S.line v) (S.line w):=by
  by_cases D:v=w
  · subst w
    exact fun E=>S.diff _ U _ V E.symm.zero
  exact (S.mid _ U _ V w D (by linear_combination H)).2

theorem Plan.edge (U:u∈S.H ∪ S.M) (V:v∈S.H ∪ S.M) (D:u≠v)
    (H:(v-u)*(w^2-S.point u)=(S.point v-S.point u)*(w-u)):
    ¬Sync (S.mark u) (S.mark v) (S.line w):=by
  rcases mem_union.mp U with T|T <;> rcases mem_union.mp V with G|G
  · rw [Plan.point,Plan.point,ite_eq_left T,ite_eq_left G] at H
    rw [Plan.mark,Plan.mark,ite_eq_left T,ite_eq_left G]
    exact S.seam _ T _ G D _ H
  · rw [Plan.point,Plan.point,ite_eq_left T,ite_eq_right (S.outer G)] at H
    rw [Plan.mark,Plan.mark,ite_eq_left T,ite_eq_right (S.outer G)]
    exact S.touch T G H
  · rw [Plan.point,Plan.point,ite_eq_right (S.outer T),ite_eq_left G] at H
    rw [Plan.mark,Plan.mark,ite_eq_right (S.outer T),ite_eq_left G]
    exact fun E=>S.touch (w:=w) G T (by linear_combination -H) E.symm
  rw [Plan.point,Plan.point,ite_eq_right (S.outer T),ite_eq_right (S.outer G)] at H
  rw [Plan.mark,Plan.mark,ite_eq_right (S.outer T),ite_eq_right (S.outer G)]
  rcases regular u v w D H with rfl|rfl
  · exact fun E=>D (S.uniq _ T _ E.zero)
  exact fun E=>D.symm (S.uniq _ G _ E.symm.zero)

theorem Plan.mixed (U:u∈S.H) (V:v∈S.M) (W:w∈S.M) (D:v≠w):
    (v-u)*(w^2-S.tip u)≠(v^2-S.tip u)*(w-u):=by
  intro H
  exact (S.mid _ U _ V w D (by linear_combination H)).1 W

theorem Plan.arc (U:u∈S.H ∪ S.M) (V:v∈S.H ∪ S.M) (D:u≠v)
    (W:w∈S.H ∪ S.M) (E:u≠w) (G:v≠w):
    (v-u)*(S.point w-S.point u)≠(S.point v-S.point u)*(w-u):=by
  intro H
  rcases mem_union.mp U with T|T <;> rcases mem_union.mp V with L|L <;>
    rcases mem_union.mp W with J|J
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_left T,ite_eq_left L,ite_eq_left J] at H
    exact S.cap _ T _ L D _ J E G H
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_left T,ite_eq_left L,ite_eq_right (S.outer J)] at H
    exact S.avoid _ T _ L D _ J H
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_left T,ite_eq_right (S.outer L),ite_eq_left J] at H
    exact S.avoid _ T _ J E v L (by linear_combination -H)
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_left T,ite_eq_right (S.outer L),ite_eq_right (S.outer J)] at H
    exact S.mixed T L J G H
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_right (S.outer T),ite_eq_left L,ite_eq_left J] at H
    exact S.avoid _ L _ J G u T (by linear_combination H)
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_right (S.outer T),ite_eq_left L,ite_eq_right (S.outer J)] at H
    exact S.mixed L T J E (by linear_combination -H)
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_right (S.outer T),ite_eq_right (S.outer L),ite_eq_left J] at H
    exact S.mixed J T L D (by linear_combination H)
  · rw [Plan.point,Plan.point,Plan.point,ite_eq_right (S.outer T),ite_eq_right (S.outer L),ite_eq_right (S.outer J)] at H
    exact (regular u v w D H).elim E.symm G.symm

@[instance_reducible] def Plan.scheme (S:Plan q d):Scheme q where
  odd:=S.odd
  hot:=S.H ∪ S.M
  tip:=S.point
  size:=d
  pos:=S.pos
  fixed:=S.bar
  colour:=S.line
  mark:=S.mark
  main_out:=fun _ U=>(S.core U).1
  main_in:=fun _ U=>(S.core U).2.1
  bar_out:=fun _ U=>(S.core U).2.2.1
  bar_in:=fun _ U=>(S.core U).2.2.2
  avoid:=fun _ U _ V D _=>S.edge U V D
  cap:=fun _ U _ V D _=>S.arc U V D
  chord:=fun _ U=>S.valid U

theorem Plan.count:S.scheme.hot.card=S.H.card+S.M.card:=card_union_of_disjoint S.sep


end
end Torus.Duplex.Sky
