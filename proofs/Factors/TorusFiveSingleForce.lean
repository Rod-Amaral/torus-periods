import TorusFiveSingleJump
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem Moves.bit_pos (m:Moves 2 a f) (A:ZMod 2) : 0<groupSize 2 a f A := by
  obtain ⟨x,hx,y,hy,ne⟩ := m
  apply card_pos.mpr
  by_cases e:f x=A
  · exact ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,e⟩⟩
  exact ⟨y,mem_filter.mpr ⟨mem_range.mpr hy,
    (by decide : ∀ a b c:ZMod 2, a≠b → a≠c → b=c) _ _ _ ne e⟩⟩

theorem bit_solid (m:¬Moves 2 a f) : ∃ A,Solid 2 a f A := by
  exact ⟨f 0,fun x hx => Classical.byContradiction fun e => m ⟨x,hx,0,by positivity,e⟩⟩

theorem OneClass.opposite (c:OneClass a (t+1) (f ∘ put i) A)
    (h:Feasible 2 (a+1+t+1+1) n z)
    (v:Tint 2 (a+1+t+1+1) (t+1) z f)
    (full:Filled (a+1+t+1) (t+1) z) (li:l≠i) :
    ¬Moves 2 (a+1+t+1) (f ∘ put l) := by
  intro m
  obtain ⟨B,ne⟩ := exists_ne A
  have g (x:ℕ) (hx:x<2^(a+1+t+1)) (e:(f ∘ put i) x=A) :
      0<load (a+1+t+1) (t+1) bit (child z i) x ∧
        load (a+1+t+1) (t+1) bit (child z i) x<2^(a+t+1) := by
    have d := full _ (put_lt i hx) _ le_rfl
    rw [load_step h.lip,v.cross_group li hx e ne] at d
    have u := m.few B
    have y := m.bit_pos B
    have eq : 2^(a+1+t+1)=2*2^(a+t+1) := by rw [pow_succ',show a+1+t=a+t+1 by omega]
    omega
  apply c.excluded ((h.raise_height (Nat.le_succ n)).restrict i) _ (le_refl (t+1))
  · intro x hx ex j tj jt
    rw [Nat.le_antisymm jt tj]
    exact (g x hx ex).2
  · exact fun x hx ex => (g x hx ex).1
  intro u e
  have eq:t=u := by omega
  subst u
  exact v.down h.lip i

theorem Tint.binary_needed (v:Tint 2 (a+2) (t+1) z f) (lip:Lip 2 z)
    (full:Filled (a+1) (t+1) z) (b:Prefix 2 (a+2) (t+1) z) (m:Moves 2 (a+2) f) :
    ∃ i:ZMod 2,Moves 2 (a+1) (f ∘ put i) := by
  by_contra! no
  have first : First 2 (a+1) f := frozen_iff.mpr no
  obtain ⟨i,l,ne⟩ := first.shift m
  have li:l≠i := by rintro rfl;exact ne rfl
  have same : Prefix 2 (a+1) (t+1) (child z i) := by
    intro x hx y hy
    have u := (v.diff (put_lt i hx) (put_lt i hy)).mp ((first i _ hx).trans (first i _ hy).symm)
    rw [dy lip,pow_succ'] at u
    exact Int.dvd_of_mul_dvd_mul_left (by decide:(↑(2:ℕ):ℤ)≠0) u
  have off : ∀ x<2^(a+1),load (a+1) (t+1) bit (child z i) x=0 := by
    intro x hx
    have d := full _ (put_lt i hx) _ le_rfl
    have lfix : Solid 2 (a+1) (f ∘ put l) (f (put l 0)) := first l
    rw [load_step lip,v.cross_group li hx (first i x hx) ne.symm,lfix.size] at d
    omega
  have hx : 0<2^(a+1) := by positivity
  have g := (full.child b lip i) 0 hx 0 (Nat.zero_le _)
  rw [prefix_quiet (lip.sub i) same off 0 hx _ (mem_units.mpr one_ne_zero)] at g
  exact (Nat.pow_pos (by decide:0<2)).ne' g.symm

#print axioms OneClass.opposite
#print axioms Tint.binary_needed
end Torus.Pencil
