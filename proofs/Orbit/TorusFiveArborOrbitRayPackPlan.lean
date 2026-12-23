import TorusFiveArborOrbitRayPackMany
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {q d:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

theorem Sync.zero {x y:Shade d} (H:Sync x y x):x=y:=by
  have E: y.val≡x.val [MOD 2^d]:=(H ⟨d,Nat.lt_succ_self _⟩).mp (Nat.ModEq.refl _)
  exact Fin.ext ((E.eq_of_lt_of_lt y.isLt x.isLt).symm)

theorem Sync.symm {x y z:Shade d} (H:Sync x y z):Sync y x z:=fun i=>(H i).symm

structure Plan (q d:ℕ) [Fact q.Prime] where
  odd:2<q
  pos:0<d
  H:Finset (ZMod q)
  M:Finset (ZMod q)
  sep:Disjoint H M
  tip:ZMod q→ZMod q
  bar:Shade d
  line:ZMod q→Shade d
  nz:bar≠0
  one:∀u∈H,line u=bar
  spare:∀m∈M,¬Sync (line m) bar 0 ∧ ¬Sync (line m) 0 bar
  uniq:∀m∈M,∀v:ZMod q,line m=line v → m=v
  avoid:∀u∈H,∀v∈H,u≠v → ∀w:ZMod q,
    (v-u)*(w^2-tip u)≠(tip v-tip u)*(w-u)
  cap:∀u∈H,∀v∈H,u≠v → ∀w∈H,u≠w → v≠w →
    (v-u)*(tip w-tip u)≠(tip v-tip u)*(w-u)
  chord:∀u∈H,∀v w:ZMod q,v≠w →
    (w-v)*(tip u-v^2)=(w^2-v^2)*(u-v) → ¬Sync (line v) (line w) 0
  mid:∀u∈H,∀v∈M,∀w:ZMod q,v≠w →
    (w-v)*(tip u-v^2)=(w^2-v^2)*(u-v) → w∉M ∧ ¬Sync 0 (line v) (line w)

variable (S:Plan q d)

def Plan.point (S:Plan q d) (u:F):F:=if u∈S.H then S.tip u else u^2
def Plan.mark (S:Plan q d) (u:F):Shade d:=if u∈S.H then 0 else S.line u

theorem Plan.outer (V:v∈S.M):v∉S.H:=fun H=>disjoint_left.mp S.sep H V

theorem Plan.index (V:v∈S.M):S.line v≠0 ∧ S.line v≠S.bar:=by
  constructor
  · intro E
    apply (S.spare v V).2
    rw [E]
    exact fun _=>Iff.rfl
  intro E
  apply (S.spare v V).1
  rw [E]
  exact fun _=>Iff.rfl

theorem Plan.core (V:v∈S.H ∪ S.M):
    ¬Sync (S.mark v) S.bar 0 ∧ ¬Sync 0 (S.line v) (S.mark v) ∧
    ¬Sync S.bar (S.mark v) (S.line v) ∧ ¬Sync (S.line v) 0 S.bar:=by
  rcases mem_union.mp V with G|G
  · rw [Plan.mark,ite_eq_left G,S.one _ G]
    exact ⟨fun H=>S.nz H.zero.symm,fun H=>S.nz H.zero.symm,fun H=>S.nz H.zero,fun H=>S.nz H.zero⟩
  rw [Plan.mark,ite_eq_right (S.outer G)]
  exact ⟨(S.spare _ G).1,fun H=>(S.index G).1 H.symm.zero,
    fun H=>(S.index G).2 H.symm.zero,(S.spare _ G).2⟩

end Torus.Duplex.Fill
