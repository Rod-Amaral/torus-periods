import TorusFiveArborOrbitRayCairnClusters
namespace Torus.Duplex.Triad
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]


abbrev B:=Fin 2
abbrev C:=Fin 4
abbrev Tail (q:ℕ) [Fact q.Prime]:={u:ZMod q // u≠0 ∧ u≠1}

class Scheme (q:ℕ) [Fact q.Prime] where
  odd:2<q
  hot:Finset (ZMod q)
  tip:ZMod q→ZMod q
  colour:ZMod q→C
  valid:∀u,colour u≠3
  one:∀u∈hot,colour u=1
  avoid:∀u∈hot,∀v∈hot,u≠v → ∀w:ZMod q,(v-u)*(w^2-tip u)≠(tip v-tip u)*(w-u)
  cap:∀u∈hot,∀v∈hot,u≠v → ∀w∈hot,u≠w → v≠w →
    (v-u)*(tip w-tip u)≠(tip v-tip u)*(w-u)
  chord:∀u∈hot,∀v w:ZMod q,v≠w →
    (w-v)*(tip u-v^2)=(w^2-v^2)*(u-v) → colour v≠colour w

theorem regular (u v w:ZMod q) (D:u≠v)
    (H:(v-u)*(w^2-u^2)=(v^2-u^2)*(w-u)):w=u ∨ w=v:=by
  have V:(w-u)*(w-v)=0:=by
    apply mul_right_cancel₀ (sub_ne_zero.mpr D.symm)
    linear_combination H
  simpa [sub_eq_zero] using V

variable [S:Scheme q]

def live (u:ZMod q):Prop:=u∈S.hot
instance (u:ZMod q):Decidable (live u):=by unfold live;infer_instance
def colour (u:ZMod q):C:=S.colour u
theorem valid (u:ZMod q):colour u≠3:=S.valid u
def tip (u:ZMod q):ZMod q:=S.tip u
abbrev Quiet (q:ℕ) [Fact q.Prime] [Scheme q]:={u:ZMod q // ¬live u}

theorem colour_on (u:ZMod q) (U:live u):colour u=1:=S.one u U

theorem colour_edge (u v w:ZMod q) (U:live u) (D:v≠w)
    (H:(w-v)*(tip u-v^2)=(w^2-v^2)*(u-v)):colour v≠colour w:=
  S.chord u U v w D H

omit [Scheme q] in
theorem tail_size:Fintype.card (Tail q)=q-2:=by
  have E:Tail q=↥(({(0:ZMod q),1}:Finset (ZMod q))ᶜ):=by
    unfold Tail
    congr 1
    ext x
    simp
  rw [Fintype.card_congr (Equiv.cast E),Fintype.card_coe,card_compl,ZMod.card]
  simp

theorem quiet_size:Fintype.card (Quiet q)=q-S.hot.card:=by
  have E:Quiet q=↥(S.hotᶜ):=by
    unfold Quiet
    congr 1
    ext x
    simp [live]
  rw [Fintype.card_congr (Equiv.cast E),Fintype.card_coe,card_compl,ZMod.card]

end Torus.Duplex.Triad
