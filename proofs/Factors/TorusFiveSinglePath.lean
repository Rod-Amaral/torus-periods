import TorusFiveSingleRay
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

def OneClass (a:ℕ) : ℕ → (ℕ→ZMod 2) → ZMod 2 → Prop
 | 0,f,A => Solid 2 (a+1) f A
 | t+1,f,A => ∃ i l:ZMod 2, l≠i ∧ OneClass a t (f ∘ put i) A ∧
     ∀ x<2^(a+1+t), f (put l x)≠A

theorem Solid.size (v:Solid 2 a f A) : groupSize 2 a f A=2^a := by
  rw [groupSize,filter_true_of_mem (fun x hx => v x (mem_range.mp hx)),card_range]

theorem OneClass.size (c:OneClass a t f A) : groupSize 2 (a+1+t) f A=2^(a+1) := by
  induction t generalizing f with
  | zero => rw [OneClass] at c; exact c.size
  | succ t ih =>
    rw [OneClass] at c
    obtain ⟨i,l,li,d,no⟩ := c
    rw [←Nat.add_assoc,group_total,two_enum li,sum_pair li.symm,ih d,groupSize]
    simp only [Function.comp_apply]
    rw [filter_eq_empty_iff.mpr (fun x hx => no x (mem_range.mp hx)),card_empty,add_zero]

theorem OneClass.some (c:OneClass a t f A) : Present 2 (a+1+t) f A := by
  have g : 0<groupSize 2 (a+1+t) f A := by rw [c.size];positivity
  obtain ⟨x,hx⟩ := card_pos.mp g
  exact ⟨x,mem_range.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

theorem OneClass.congr (c:OneClass a t f A) (hx:x<2^(a+1+t)) (hy:y<2^(a+1+t))
    (ex:f x=A) (ey:f y=A) : (2:ℤ)^t∣(y:ℤ)-x := by
  induction t generalizing f x y with
  | zero => simp
  | succ t ih =>
    rw [OneClass] at c
    obtain ⟨i,l,li,d,no⟩ := c
    obtain ⟨r,x,px,rfl⟩ := breakdown hx
    obtain ⟨u,y,py,rfl⟩ := breakdown hy
    have same : ∀ j:ZMod 2, j=i ∨ j=l :=
      fun j => (by decide : ∀ i l j:ZMod 2,l≠i → j=i ∨ j=l) _ _ _ li
    have er := (same r).resolve_right (by rintro rfl;exact no x px ex)
    have eu := (same u).resolve_right (by rintro rfl;exact no y py ey)
    subst r u
    rw [dx,pow_succ']
    exact mul_dvd_mul_left _ (ih d px py ex ey)

theorem CanCut.binary_zero (h:Feasible 2 (a+1) n z)
    (v:CanCut 2 a (d+1) z) (hx:x<2^(a+1)) :
    load (a+1) d bit z x=0 := by
  induction d generalizing z with
  | zero =>
    obtain ⟨r,nr,g⟩ := v 0 (by decide)
    exact spare h.lip (limited h.free) nr g x hx _ (mem_units.mpr one_ne_zero)
  | succ d ih =>
    obtain ⟨r,nr,g⟩ := v 0 (by omega)
    have q := spare h.lip (limited h.free) nr g
    have more : CanCut 2 a (d+1) (Torus.Tree.cut 2 (a+1) z) := by
      intro t ht
      obtain ⟨l,nl,u⟩ := v (t+1) (by omega)
      exact ⟨l,nl,fun x hx => by rw [←shift_load h.lip q _ _ hx];exact u x hx⟩
    rw [shift_load h.lip q _ _ hx]
    exact ih ((h.raise_height (Nat.le_succ n)).cut q) more

#print axioms OneClass.congr
#print axioms CanCut.binary_zero
end Torus.Pencil
