import TorusFiveArborOrbitRayGoldExact
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]


abbrev B:=Fin 2
abbrev Tail (q:ℕ) [Fact q.Prime]:={u:ZMod q // u≠0 ∧ u≠1}
abbrev Shade (d:ℕ):=Fin (2^d)

def Sync {d:ℕ} (x y z:Shade d):Prop:=
  ∀r:Fin (d+1),x.val≡z.val [MOD 2^r.val] ↔ y.val≡z.val [MOD 2^r.val]

instance {d:ℕ} (x y z:Shade d):Decidable (Sync x y z):=by unfold Sync;infer_instance

class Scheme (q:ℕ) [Fact q.Prime] where
  odd:2<q
  hot:Finset (ZMod q)
  tip:ZMod q→ZMod q
  size:ℕ
  pos:0<size
  fixed:Shade size
  colour:ZMod q→Shade size
  mark:ZMod q→Shade size
  main_out:∀u∈hot,¬Sync (mark u) fixed 0
  main_in:∀u∈hot,¬Sync 0 (colour u) (mark u)
  bar_out:∀u∈hot,¬Sync fixed (mark u) (colour u)
  bar_in:∀u∈hot,¬Sync (colour u) 0 fixed
  avoid:∀u∈hot,∀v∈hot,u≠v → ∀w:ZMod q,
    (v-u)*(w^2-tip u)=(tip v-tip u)*(w-u) → ¬Sync (mark u) (mark v) (colour w)
  cap:∀u∈hot,∀v∈hot,u≠v → ∀w∈hot,u≠w → v≠w →
    (v-u)*(tip w-tip u)≠(tip v-tip u)*(w-u)
  chord:∀u∈hot,∀v w:ZMod q,v≠w →
    (w-v)*(tip u-v^2)=(w^2-v^2)*(u-v) → ¬Sync (colour v) (colour w) (mark u)

theorem regular (u v w:ZMod q) (D:u≠v)
    (H:(v-u)*(w^2-u^2)=(v^2-u^2)*(w-u)):w=u ∨ w=v:=by
  have V:(w-u)*(w-v)=0:=by
    apply mul_right_cancel₀ (sub_ne_zero.mpr D.symm)
    linear_combination H
  simpa [sub_eq_zero] using V

variable [S:Scheme q]

def live (u:ZMod q):Prop:=u∈S.hot
instance (u:ZMod q):Decidable (live u):=by unfold live;infer_instance
abbrev width (q:ℕ) [Fact q.Prime] [V:Scheme q]:=V.size
abbrev C (q:ℕ) [Fact q.Prime] [Scheme q]:=Shade (width q)
def colour (u:ZMod q):C q:=S.colour u
def mark (u:ZMod q):C q:=S.mark u
def fixed (q:ℕ) [Fact q.Prime] [V:Scheme q]:C q:=V.fixed
def tip (u:ZMod q):ZMod q:=S.tip u
abbrev Quiet (q:ℕ) [Fact q.Prime] [Scheme q]:={u:ZMod q // ¬live u}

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

end Torus.Duplex.Fill
