import TorusFiveSingleForce
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem group_bit (f:ℕ→ZMod 2) (ne:B≠A) (a:ℕ) :
    groupSize 2 a f A+groupSize 2 a f B=2^a := by
  have g : (∑ A:ZMod 2,groupSize 2 a f A)=2^a := by
    unfold groupSize
    simp only [card_filter]
    rw [sum_comm]
    simp
  rwa [two_enum ne,sum_pair ne.symm] at g

theorem Tint.binary_solid (v:Tint 2 (a+2) (t+1) z f) (lip:Lip 2 z)
    (full:Filled (a+1) (t+1) z)
    (li:l≠i) (fix:Solid 2 (a+1) (f ∘ put l) A) (pos:0<groupSize 2 (a+1) (f ∘ put i) A) :
    2^(a+1)≤2*groupSize 2 (a+1) (f ∘ put i) A := by
  by_contra! e
  obtain ⟨B,ba⟩ := exists_ne A
  have u := group_bit (f ∘ put i) ba (a+1)
  have same : Prefix 2 (a+1) (t+1) (child z l) := by
    intro x hx y hy
    have q := (v.diff (put_lt l hx) (put_lt l hy)).mp ((fix x hx).trans (fix y hy).symm)
    rw [dy lip,pow_succ'] at q
    exact Int.dvd_of_mul_dvd_mul_left (by decide:(↑(2:ℕ):ℤ)≠0) q
  have bill (x:ℕ) (hx:x<2^(a+1)) :
      2*load (a+1) (t+1) bit (child z l) x = groupSize 2 (a+1) (f ∘ put i) A := by
    have g := full _ (put_lt l hx) _ le_rfl
    rw [load_step lip,v.cross_group li.symm hx (fix x hx) ba] at g
    omega
  have off : ∀ x<2^(a+1),2*load (a+1) (t+1) bit (child z l) x < 2^a := by
    intro x hx
    rw [bill _ hx]
    rw [pow_succ'] at e
    omega
  have hx : 0<2^(a+1) := by positivity
  have g := bill _ hx
  rw [same.gap (lip.sub l) off _ hx] at g
  omega

theorem OneClass.swap (c:OneClass a 1 f A) (ne:B≠A) :
    OneClass a 1 f B := by
  rw [OneClass] at c ⊢
  obtain ⟨i,l,li,h,g⟩ := c
  rw [OneClass] at h
  refine ⟨l,i,li.symm,?_,fun x hx d => ne (d.symm.trans (h x hx))⟩
  rw [OneClass]
  intro x hx
  exact (by decide : ∀ A B C:ZMod 2, B≠A → C≠A → C=B) _ _ _ ne (g x hx)

theorem OneClass.extend_unique (c:OneClass a (t+1) (f ∘ put i) A)
    (li:l≠i) (fix:Solid 2 (a+1+t+1) (f ∘ put l) B)
    (v:Tint 2 (a+1+t+1+1) (t+1) z f) (lip:Lip 2 z)
    (full:Filled (a+1+t+1) (t+1) z) :
    ∃ C,OneClass a (t+1+1) f C := by
  by_cases ne:B=A
  · subst B
    have size : groupSize 2 (a+1+t+1) (f ∘ put i) A=2^(a+1) := c.size
    have pos : 0<groupSize 2 (a+1+t+1) (f ∘ put i) A := by rw [size];positivity
    have g := v.binary_solid lip full li fix pos
    rw [size,←pow_succ'] at g
    have b := (Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp g
    have q:t=0 := by omega
    subst t
    obtain ⟨C,ca⟩ := exists_ne A
    refine ⟨C,?_⟩
    rw [OneClass]
    exact ⟨i,l,li,c.swap ca,fun x hx e => ca (e.symm.trans (fix _ hx))⟩
  refine ⟨A,?_⟩
  rw [OneClass]
  exact ⟨i,l,li,c,fun x hx e => ne ((fix _ hx).symm.trans e)⟩

#print axioms Tint.binary_solid
#print axioms OneClass.extend_unique
end Torus.Pencil
