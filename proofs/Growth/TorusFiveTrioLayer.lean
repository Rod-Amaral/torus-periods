import TorusFiveTrioDeep
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {D:ℕ} {U:ℤ}
theorem layer_eq (B:Shared z (color z i j) D U) (hz:Lip 3 z)
    (e:color z i j=color z l t)
    (a:gap 2 D r z (put i j.val)=0) (b:gap 2 D r z (put l t.val)=0) :
    cross 1 D r z i j.val%3=cross 1 D r z l t.val%3 := by
  have E:(3:ℤ)^D∣z (put l t.val)-z (put i j.val):=by
    simpa using dvd_sub (B _ _ e.symm) (B _ _ rfl)
  have D':=dvd_sub_comm.mp E
  have u:=le_gap (put_lt i (val_lt j)) D' r
  have v:=le_gap (put_lt l (val_lt t)) E r
  have w:load 2 D r z (put i j.val)=load 2 D r z (put l t.val) := by
    rw [b,add_zero] at u
    rw [a,add_zero] at v
    exact u.antisymm v
  rw [load_step hz,load_step hz] at w
  omega


def Aligned (z:ℕ→ℤ) (i:T) (D b:ℕ) :=
  ∀l j r:T,(l=i ∨ l=i+1)→(∃t:T,t≠j ∧ color z l t=color z l j)→
    r≠0 ∨ D=b→gap 2 D r z (put l j.val)=0

theorem layer_sync (H:Label z) (h:Feasible 3 2 (b+3) z) (flat:¬Active (root 3 z))
    (p:pair (frequent H) (single H) i) (B:Shared z (frequent H i) D U) (hd:2≤D)
    (no:Aligned z i D b) (r:T) (ok:r≠0 ∨ D=b) :
    let a:=readAt z D U i (H.A i)
    let u:=readAt z D U i (H.B i)
    let c:=readAt z D U (i+1) (H.A (i+1))
    let d:=readAt z D U (i+1) (H.B (i+1))
    let e:=readAt z D U (i-1) (H.C (i-1))
    col2 a u c d e r≤3 ∧ col0 c d e a r%3=col0 c d e u r%3 ∧
    col0 c d e a r%3=col1 a u e c r%3 ∧ col0 c d e a r%3=col1 a u e d r%3 := by
  dsimp only
  have Z (l j:T) (eq:l=i ∨ l=i+1) (e:color z l j=frequent H l) :
      gap 2 D r z (put l j.val)=0 := no l j r eq (twin H e) ok
  have A:=Z i (H.A i) (.inl rfl) rfl
  have B1:=Z i (H.B i) (.inl rfl) (H.same i)
  have C:=Z (i+1) (H.A (i+1)) (.inr rfl) rfl
  have D:=Z (i+1) (H.B (i+1)) (.inr rfl) (H.same _)
  have q:color z i (H.A i)=frequent H i:=rfl
  have w:color z (i+1) (H.A (i+1))=frequent H (i+1):=rfl
  refine ⟨deep_third_limit H h flat B hd p r ok,?_⟩
  rw [←deep_left_match H h.lip flat B hd p q,←deep_left_match H h.lip flat B hd p (H.same i),
    ←deep_right_match H h.lip flat B hd p w,←deep_right_match H h.lip flat B hd p (H.same (i+1))]
  exact ⟨layer_eq (i:=i) (j:=H.A i) B h.lip (H.same i).symm A B1,layer_eq (i:=i) (j:=H.A i) B h.lip (q.trans p.1) A C,
    layer_eq (i:=i) (j:=H.A i) B h.lip ((q.trans p.1).trans (H.same _).symm) A D⟩

#print axioms layer_sync
end Torus.Pencil.Trio
