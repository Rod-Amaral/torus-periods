import TorusFiveDuplexCost
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

def twiceAt (R:T→T) (i r:T) := oneIf (R (i+1)) (R i+r)+oneIf (R (i+1)) (R i+r)+
    (oneIf (R (i-1)) (R i-r)+oneIf (R (i-1)) (R i-r))

theorem isolated (R:T→T) (nr:r≠0) (e:∀i:T,twiceAt R i r≤2) : ∃i:T,twiceAt R i r=0:=by
  have t:∀u v w s:T,s≠0→(∀i:T,twiceAt (triple u v w) i s≤2) → ∃i:T,twiceAt (triple u v w) i s=0:=by decide
  have w:=t (R 0) (R 1) (R 2)
  rw [recode] at w
  exact w r nr e

theorem unified.empty (H:Label z) (u:unified (frequent H) (single H) c t)
    (b:Both 0 z) (h:Feasible 3 2 (n+6) z) (flat:¬Active (root 3 z))
    (nr:r≠0) (low:∀ i:T,load 2 2 r z (put i (H.A i).val)≤2) :
    ∃i:T,load 2 2 r z (put i (H.A i).val)=0:=by
  let U:=z (put (0:T) (H.A 0).val)
  have f (i:T):color z i (H.A i)=c:=(u i).1
  have B:Shared z c 2 U:=fun l j w=>(low_two h.lip flat 0 (H.A 0) l j).mpr (w.trans (f 0).symm)
  have eq (i:T):readAt z 2 U i (H.B i)=readAt z 2 U i (H.A i):=
    hold h.lip flat B (by decide) (H.diff i) ((H.same i).trans (f _)) (f _)
      (fun r nr=>b r nr _ (put_lt i (val_lt _)))
  let R:=fun i:T=>readAt z 2 U i (H.A i)
  have D (i:T):cross 1 2 r z i (H.A i).val=twiceAt R i r:=by
    rw [deep_third h.lip flat B (by decide) (f i),←(u (i+1)).1,H.deep_pair,eq,(u (i+1)).1,
      ←(u (i-1)).1,H.deep_pair,eq]
    rfl
  have L (i:T):load 2 2 r z (put i (H.A i).val)=twiceAt R i r:=by
    have g:=low i
    rw [load_step h.lip,D] at g ⊢
    omega
  obtain ⟨i,q⟩:=isolated R nr (fun i=>by rw [←L];exact low _)
  exact ⟨i,(L _).trans q⟩

#print axioms unified.empty

end Torus.Pencil.Trio.Deeper
