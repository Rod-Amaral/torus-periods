import TorusFiveArborOrbitRayPackGuard
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


def anchor (q:ℕ) [Fact q.Prime] [P:Scheme q]:Tail q:=
  ⟨-1,by simp,(Loom.sign_ne P.odd).symm⟩

def turn (x y:B):B:=if x=y then 0 else 1

def send (x:B):Tag q c r s→Fill.Tag q c 1
  | .main e=>if x=e.2 then .main e.1 else .solid 0
  | .bar e=>if x=e.2 then .bar e.1 else .rest e.1 (anchor q)
  | .rest e d=>.rest e ⟨d.val,d.property.1,d.property.2.1⟩
  | _=>.solid 0

def view (x:B) (i:Node q c r s):Fill.Node q c 1:=(send x i.1,turn x i.2.1,i.2.2)

def owns (x:B) (t:Tag q c r s):Prop:=∃e:Fin c,t=.main (e,x) ∨ t=.bar (e,x)

theorem turn_eq {a b x:B}:turn x a=turn x b ↔ a=b:=by revert a b x;decide +kernel

theorem main_view (x:B) (t:Tag q c r s) (e:Fin c):send x t=.main e ↔ t=.main (e,x):=by
  cases t with
  | main h=>
    rcases h with ⟨f,y⟩
    by_cases H:x=y
    · subst y;simp [send]
    simp [send,H,Ne.symm H]
  | bar h=>simp [send];split <;> simp
  | _=>simp [send]

theorem bar_view (x:B) (t:Tag q c r s) (e:Fin c):send x t=.bar e ↔ t=.bar (e,x):=by
  cases t with
  | bar h=>
    rcases h with ⟨f,y⟩
    by_cases H:x=y
    · subst y;simp [send]
    simp [send,H,Ne.symm H]
  | main h=>simp [send];split <;> simp
  | _=>simp [send]

theorem own_value (H:owns x i.1):Fill.value (view x i)=value i:=by
  rcases i with ⟨t,z,w⟩
  rcases H with ⟨e,A|A⟩
  · change t=.main (e,x) at A
    subst t
    by_cases D:x=z
    · subst z;simp [view,turn,send,Fill.value,value]
    simp [view,turn,send,Fill.value,value,D,Ne.symm D]
  change t=.bar (e,x) at A
  subst t
  simp [view,turn,send,Fill.value,value]

theorem own_ne (I:owns x i.1) (N:i≠j):view x i≠view x j:=by
  intro E
  obtain ⟨U,V⟩:=Prod.mk.inj E
  have P:i.1=j.1:=by
    rcases I with ⟨e,A|A⟩
    · exact A.trans ((main_view x _ e).mp (U.symm.trans ((main_view x _ e).mpr A))).symm
    exact A.trans ((bar_view x _ e).mp (U.symm.trans ((bar_view x _ e).mpr A))).symm
  exact N (Prod.ext P (Prod.ext (turn_eq.mp (Prod.mk.inj V).1) (Prod.mk.inj V).2))

end Torus.Duplex.Pack
