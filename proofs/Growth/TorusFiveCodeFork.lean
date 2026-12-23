import TorusFiveCodeHold
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {D:ℕ} {U:ℤ}

def law (a b c r:T) :=
  let v:=oneIf b (a+r)+oneIf c (a-r)
  v≠0 → oneIf c (b+r)+(oneIf a (b-r)+oneIf a (b-r))≤v ∧
    (oneIf a (c+r)+oneIf a (c+r))+oneIf b (c-r)≤v

instance law_dec (a b c r:T) : Decidable (law a b c r) := by unfold law;infer_instance

theorem law_test : ∀a b c:T,(∀r:T,r≠0→law a b c r) → b=a ∧ c=a := by decide
theorem law_end : ∀a b c:T,(∀r:T,law a b c r) → False := by decide

theorem CapDown (h:Feasible 3 2 6 z) (nr:D=3 ∨ r≠0)
    (w:gap 2 D r z (put i j.val)=0) (eq:(3:ℤ)^D∣z (put l t.val)-z (put i j.val))
    (v:cross 1 D r z i j.val≠0) :
    cross 1 D r z l t.val≤cross 1 D r z i j.val := by
  have F:load 2 D r z (put i j.val)≤3^1:=by
    rcases nr with rfl|e
    · exact top_limit h.free (by decide) (put_lt i (val_lt j)) r
    exact load_any h.free (put_lt i (val_lt j)) e
  have g:=le_gap (put_lt l (val_lt t)) eq r
  change load 2 D r z (put l t.val) ≤ load 2 D r z (put i j.val) + gap 2 D r z (put i j.val) at g
  rw [w,load_step h.lip,load_step h.lip] at g
  rw [load_step h.lip] at F
  omega

theorem law_of (H:Label z) (h:Feasible 3 2 6 z) (flat:¬Active (root 3 z))
    (B:Shared z (frequent H i) D U) (hd:2≤D) (nr:D=3 ∨ r≠0)
    (p:forkRow (frequent H) (single H) i)
    (eq:readAt z D U i (H.B i)=readAt z D U i (H.A i))
    (w:gap 2 D r z (put i (H.A i).val)=0) :
    law (readAt z D U i (H.A i)) (readAt z D U (i+1) (H.C (i+1)))
      (readAt z D U (i-1) (H.C (i-1))) r := by
  have Eq (l:T) (e:frequent H i=single H l):
      (3:ℤ)^D∣z (put l (H.C l).val)-z (put i (H.A i).val):=by
    simpa using dvd_sub (B _ (H.C l) e.symm) (B _ (H.A i) rfl)
  have f:=CapDown (j:=H.A i) (t:=H.C (i+1)) h nr w (Eq _ p.1)
  have g:=CapDown (j:=H.A i) (t:=H.C (i-1)) h nr w (Eq _ p.2.1)
  have q:color z i (H.A i)=frequent H i:=rfl
  have x:=deep_third h.lip flat B hd q r
  rw [p.1,H.deep_single,←p.1,p.2.1,H.deep_single] at x
  have y:=deep_third h.lip flat B hd (i:=i+1) (j:=H.C (i+1)) p.1.symm r
  rw [(by decide:∀i:T,i+1+1=i-1) i,add_sub_cancel_right,H.deep_pair,eq,p.2.1,H.deep_single] at y
  have z':=deep_third h.lip flat B hd (i:=i-1) (j:=H.C (i-1)) p.2.1.symm r
  rw [sub_add_cancel,(by decide:∀i:T,i-1-1=i+1) i,H.deep_pair,eq,p.1,H.deep_single] at z'
  rw [x,y] at f
  rw [x,z'] at g
  exact fun v=>⟨f v,g v⟩

#print axioms law_of

end Torus.Pencil.Trio
