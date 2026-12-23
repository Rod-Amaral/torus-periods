import TorusFiveAxleCode
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

structure Lock (a n:ℕ) (z u:ℕ→ℤ) : Prop where
  ok : Feasible 2 (a+2) n z
  flat : Prefix 2 (a+2) 1 z
  mid : UniformAt (a+1) 1 (2^a) z
  odd : ∀ x<2^(a+2),¬(2:ℤ)∣u x
  ban : Avoids (a+2) z u
  stable : ∀ (x:ℕ),x<2^(a+2) → ∀ (y:ℕ),y<2^(a+2) → (2:ℤ)∣(y:ℤ)-x → (4:ℤ)∣z y-z x → (4:ℤ)∣u y-u x
  sync : ∀ (x:ℕ),x<2^(a+2) → ∀ (y:ℕ),y<2^(a+2) → (2:ℤ)∣(y:ℤ)-x → (SameCost (a+1) z x y ↔ (4:ℤ)∣u y-u x)

def tfour (w:ℤ) : ℕ := if w%4=2 then 1 else 0

set_option maxHeartbeats 1500000 in
theorem tiny_square : ∀ a b c e f:Fin 4,
    let A:ℤ:=a.val
    let B:ℤ:=b.val
    let C:ℤ:=c.val
    let E:ℤ:=e.val
    let F:ℤ:=f.val
    ¬2∣B → ¬2∣C-A → ¬2∣E → ¬2∣F →
    ¬4∣A-E → ¬4∣C-E*3 → ¬4∣A-B+F → ¬4∣C-B-F →
    tfour A+tfour C≤1 ∧ tfour (A-B)+tfour (C-B)≤1 ∧
    (tfour A+tfour C=tfour (A-B)+tfour (C-B) ↔ ¬4∣F-E) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem incompatible (z u:ℕ→ℤ)
    (a:(2:ℤ)∣z 1-z 0) (b:(2:ℤ)∣z 2-z 0) (c:(2:ℤ)∣z 3-z 0)
    (d:¬(4:ℤ)∣z 2-z 0) (e:¬(4:ℤ)∣z 3-z 1)
    (o:¬(2:ℤ)∣u 0) (p:¬(2:ℤ)∣u 2)
    (r:¬(8:ℤ) ∣ z 1-z 0-2*u 0*1)
    (s:¬(8:ℤ) ∣ z 3-z 0-2*u 0*3)
    (v:¬(8:ℤ) ∣ z 1-z 2-2*u 2*(-1))
    (w:¬(8:ℤ) ∣ z 3-z 2-2*u 2*1) :
    stripes z 0≤1 ∧ stripes z 2≤1 ∧ (stripes z 0=stripes z 2 ↔ ¬(4:ℤ)∣u 2-u 0) := by
  let H (w:ℤ): Fin 4 := ⟨(w%4).toNat,by omega⟩
  have rep (w:ℤ) : ((H w).val:ℤ)=w%4 := by unfold H;simp only;omega
  have tok (x w:ℤ) (e:(2:ℤ)∣x) (g:(2:ℤ)∣w) :
      token 2 (x-w) = tfour (↑(H (x/2)).val-↑(H (w/2)).val) := by
    simp only [token,tfour,Exact,Nat.cast_ofNat,show (2:ℤ)^2=4 by decide,
      show (2:ℤ)^(2+1)=8 by decide,rep]
    split_ifs <;> omega
  have sc := tiny_square (H ((z 1-z 0)/2)) (H ((z 2-z 0)/2)) (H ((z 3-z 0)/2)) (H (u 0)) (H (u 2))
  simp only [rep] at sc
  have q0 (x:ℤ) (e:(2:ℤ)∣x) : token 2 x=tfour ((x/2)%4) := by
    simpa [rep] using tok x 0 e (dvd_zero _)
  have q2 (x:ℤ) (e:(2:ℤ)∣x-z 0) : token 2 (x-z 2)=tfour (((x-z 0)/2)%4-((z 2-z 0)/2)%4) := by
    simpa only [rep,sub_sub_sub_cancel_right] using tok (x-z 0) (z 2-z 0) e b
  rw [stripes,stripes,q0 _ a,q0 _ c,q2 _ a,q2 _ c]
  have rel : (4:ℤ)∣u 2-u 0 ↔ (4:ℤ)∣u 2%4-u 0%4 := by omega
  rw [rel]
  apply sc <;> omega

theorem Lock.stop (g:Lock a n z u) : Prefix 2 (a+2) 2 z := by
  by_contra v
  have h : BinaryFork a n z := ⟨g.ok,g.flat,g.mid,v⟩
  have pos : 4≤2^(a+2) := Nat.pow_le_pow_right (by decide:0<2) (show 2≤a+2 by omega)
  have e0 : 0<2^(a+2) := by omega
  have e1 : 1<2^(a+2) := by omega
  have e2 : 2<2^(a+2) := by omega
  have e3 : 3<2^(a+2) := by omega
  obtain ⟨p,q,r⟩ := h.even
  obtain ⟨a0,a2,k⟩ := incompatible z u p q r (h.alternates 0) (h.alternates bit)
    (g.odd 0 e0) (g.odd 2 e2)
    (by simpa using g.ban.local_diff e0 e1 (by decide) (g.odd 0 e0))
    (by simpa using g.ban.local_diff e0 e3 (by decide) (g.odd 0 e0))
    (by simpa using g.ban.local_diff e2 e1 (by decide) (g.odd 2 e2))
    (by simpa using g.ban.local_diff e2 e3 (by decide) (g.odd 2 e2))
  have no := (g.sync 0 e0 2 e2 (by decide)).symm.trans ((h.compare a0 a2).trans k)
  exact not_iff_self no.symm

#print axioms incompatible
#print axioms Lock.stop
end Torus.Pencil
