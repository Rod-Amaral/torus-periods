import TorusFiveTrioPanel
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem val_lt (u:T) : u.val<3^1 := by rw [pow_one];exact ZMod.val_lt u

theorem congr (hz:Lip 3 z) (flat:¬Active (root 3 z)) (e:color z i j=color z l t)
    (a:gap 2 2 r z (put i j.val)=0) (b:gap 2 2 r z (put l t.val)=0) :
    cross 1 2 r z i j.val%3=cross 1 2 r z l t.val%3 := by
  have E:=(low_two hz flat i j l t).mpr e.symm
  have D:=(low_two hz flat l t i j).mpr e
  have u:=le_gap (put_lt i (val_lt j)) D r
  have v:=le_gap (put_lt l (val_lt t)) E r
  have w:load 2 2 r z (put i j.val)=load 2 2 r z (put l t.val) := by
    rw [b,add_zero] at u
    rw [a,add_zero] at v
    exact u.antisymm v
  rw [load_step hz,load_step hz] at w
  omega

theorem pair_gap (H:Label z) (h:Feasible 3 2 5 z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) :
    ∃l j r:T,(l=i ∨ l=i+1) ∧ color z l j=frequent H l ∧
      1≤gap 2 2 r z (put l j.val) := by
  by_contra! no
  apply incompatible (next z i (H.A i)) (next z i (H.B i))
    (next z (i+1) (H.A (i+1))) (next z (i+1) (H.B (i+1)))
    (next z (i-1) (H.C (i-1)))
  intro r
  have Z (l j:T) (eq:l=i ∨ l=i+1) (e:color z l j=frequent H l) :
      gap 2 2 r z (put l j.val)=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (no l j r eq e))
  have A:=Z i (H.A i) (.inl rfl) rfl
  have B:=Z i (H.B i) (.inl rfl) (H.same i)
  have C:=Z (i+1) (H.A (i+1)) (.inr rfl) rfl
  have D:=Z (i+1) (H.B (i+1)) (.inr rfl) (H.same _)
  have q:color z i (H.A i)=frequent H i:=rfl
  have w:color z (i+1) (H.A (i+1))=frequent H (i+1):=rfl
  refine ⟨third_limit H h flat p r,?_⟩
  rw [←left_match H h.lip flat p q,←left_match H h.lip flat p (H.same i),
    ←right_match H h.lip flat p w,←right_match H h.lip flat p (H.same (i+1))]
  exact ⟨congr h.lip flat (H.same i).symm A B,congr h.lip flat (q.trans p.1) A C,
    congr h.lip flat ((q.trans p.1).trans (H.same _).symm) A D⟩

#print axioms pair_gap

end Torus.Pencil.Trio
