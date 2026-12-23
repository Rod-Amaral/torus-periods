import TorusFiveHoleCost
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


def Loss (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) (r:ZMod p) :=
  r≠0 ∧ ∃ y<p^(a+1), (p:ℤ)^d ∣ z y-z x ∧ load (a+1) d r z x<load (a+1) d r z y

theorem Shield.loss (g:Shield p a d z x r) : Loss p a d z x r := by
  obtain ⟨nr,v,y,hy,u,w⟩ := g
  exact ⟨nr,y,hy,u,by rw [v,w];exact Nat.pow_pos (prime p).pos⟩

theorem Loss.branch (lip:Lip p z) (g:Loss p a d (child z i) x r) :
    Loss p (a+1) d z (put i x) r := by
  obtain ⟨nr,y,hy,u,w⟩ := g
  refine ⟨nr,_,put_lt i hy,?_,?_⟩
  · rw [dy lip]
    exact dvd_mul_of_dvd_right u _
  rw [load_step lip,load_step lip,identical_cross lip u]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left w (prime p).pos) _

theorem Loss.lift (lip:Lip p z) (q:Quiet p (a+1) z) (hx:x<p^(a+1))
    (g:Loss p a d (Torus.Tree.cut p (a+1) z) x r) : Loss p a (d+1) z x r := by
  obtain ⟨nr,y,hy,u,w⟩ := g
  refine ⟨nr,y,hy,?_,?_⟩
  · rw [cut_diff lip q hx hy,pow_succ']
    exact mul_dvd_mul_left _ u
  rwa [shift_load lip q _ _ hx,shift_load lip q _ _ hy]

theorem Loss.pos (g:Loss p a d z x r) (q:Quiet p (a+1) z) : 0<d := by
  obtain ⟨nr,y,hy,_,w⟩ := g
  by_contra! no
  rw [show d=0 by omega,q y hy r (mem_units.mpr nr)] at w
  omega

def Deficit (p a b k:ℕ) [Fact p.Prime] (z:ℕ→ℤ) :=
  ∃ x<p^(a+1), ∃ S:Finset (ℕ×ZMod p), S.card=k ∧
    (∀ w∈S, w.1≤b ∧ Shield p a w.1 z x w.2) ∧
    ∃ d≤b, ∃ r, (d,r)∉S ∧ Loss p a d z x r

theorem Deficit.keep (h:Feasible p (a+2) n z) (v:Deficit p a b k (child z i)) :
    Deficit p (a+1) b k z := by
  obtain ⟨x,hx,S,c,g,d,le,r,ne,w⟩ := v
  exact ⟨put i x,put_lt i hx,S,c,fun w hw => ⟨(g w hw).1,(g w hw).2.branch h⟩,
    d,le,r,ne,w.branch h.lip⟩

theorem Deficit.up (lip:Lip p z) (q:Quiet p (a+1) z)
    (v:Deficit p a b k (Torus.Tree.cut p (a+1) z)) : Deficit p a (b+1) k z := by
  obtain ⟨x,hx,S,c,g,d,le,r,ne,w⟩ := v
  let J (u:ℕ×F) : ℕ×F := (u.1+1,u.2)
  have inj : Function.Injective J := by
    rintro ⟨d,r⟩ ⟨e,s⟩ eq
    simpa [J] using eq
  refine ⟨x,hx,S.image J,by rw [card_image_of_injective _ inj,c],?_,d+1,
    Nat.succ_le_succ le,r,?_,w.lift lip q hx⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    exact ⟨Nat.succ_le_succ (g t ht).1,(g t ht).2.lift lip q hx⟩
  intro t
  obtain ⟨u,hu,eq⟩ := mem_image.mp t
  exact ne (inj (show J u=J (d,r) from eq) ▸ hu)

#print axioms Deficit.up
#print axioms Deficit.keep
end Torus.Pencil
