import TorusFiveSingleHalf
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem Tint.one_class (h:Feasible 2 (a+1+t+1) n z)
    (b:Prefix 2 (a+1+t+1) t z) (v:Tint 2 (a+1+t+1) t z f)
    (m:Moves 2 (a+1+t+1) f) (full:Filled (a+1+t) t z) :
    ∃ A,OneClass a (t+1) f A := by
  induction t generalizing z f with
  | zero =>
    have w : First 2 (a+1) f := v.first (fun _ _ _ _ d => h.lip d)
    obtain ⟨i,l,ne⟩ := w.shift m
    refine ⟨f (put i 0),?_⟩
    rw [OneClass]
    refine ⟨i,l,by rintro rfl;exact ne rfl,?_,fun x hx e => ne (e.symm.trans (w _ _ hx))⟩
    rw [OneClass]
    exact w i
  | succ t ih =>
    rw [←Nat.add_assoc (a+1) t 1] at h b v m full
    obtain ⟨i,mi⟩ := v.binary_needed h.lip full b m
    obtain ⟨l,li⟩ := exists_ne i
    obtain ⟨A,c⟩ := ih ((h.raise_height (Nat.le_succ n)).restrict i) (b.down h.lip i)
      (v.down h.lip i) mi (full.child b h.lip i)
    obtain ⟨B,fix⟩ := bit_solid (c.opposite h v full li)
    exact c.extend_unique li fix v h.lip full

def SingleDigit (a t:ℕ) (z:ℕ→ℤ) :=
  ∃ x<2^a, ((range (2^a)).filter (fun y => (2:ℤ)^(t+1) ∣ z y-z x)).card=2^(a-(t+1)) ∧
    ∀ y<2^a, (2:ℤ)^(t+1) ∣ z y-z x ↔ (2:ℤ)^(t+1) ∣ (y:ℤ)-x

theorem Feasible.single_bit (h:Feasible 2 (a+2) (2*(a+2)-1) z) (le:t≤a)
    (b:Prefix 2 (a+2) t z) (change:¬Prefix 2 (a+2) (t+1) z) :
    SingleDigit (a+2) t z := by
  have full := h.filled.lower le
  let k:=a-t
  rw [show a+2=k+1+t+1 by unfold k;omega] at h b change ⊢
  rw [show a+1=k+1+t by unfold k;omega] at full
  obtain ⟨f,v⟩ := b.tint
  obtain ⟨A,c⟩ := v.one_class (a:=k) h b (v.moves change) full
  obtain ⟨x,hx,e⟩ := c.some
  refine ⟨x,hx,?_,?_⟩
  · rw [show k+1+t+1-(t+1)=k+1 by omega,←c.size,groupSize]
    apply congrArg Finset.card
    apply filter_congr
    intro y hy
    rw [←e]
    exact (v.diff hx (mem_range.mp hy)).symm.trans eq_comm
  intro y hy
  exact ⟨fun g => c.congr hx hy e (((v.diff hx hy).mpr g).symm.trans e),fun g => h.lip g⟩

#print axioms Tint.one_class
#print axioms Feasible.single_bit
end Torus.Pencil
