import TorusFiveFlipTwice
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)
variable {u:ℕ}
variable {S T:Finset ℕ}

theorem thin_rectangle (ha:6≤a) :
    2*tau (2^a) (2^(a+1))+12 < 3*2^a := by
  rcases ha.eq_or_lt with rfl|e
  · have g := PrimeBudget.ceiling (p:=2) (a:=6) (h:=1) (k:=88)
      Nat.prime_two (by decide) (by decide) (by decide)
    omega
  have g := PrimeBudget.density Nat.prime_two (a:=a) (by omega) 1
  rw [show 2-1=1 by decide,mul_one,one_mul] at g
  have high : 128≤2^a := Nat.pow_le_pow_right (by decide:0<2) (show 7≤a by omega)
  have f := (Nat.mul_le_mul_right _ (show 8≤a+1 by omega)).trans g
  omega

theorem Feasible.penultimate (ht:3≤t)
    (h:Feasible 2 (t+4) (2*(t+4)-1) z) :
    ¬Prefix 2 (t+4) (t+1) z := by
  intro b
  have full := h.filled.lower (show t+1≤t+2 by omega)
  have diff := h.last_flip (by omega)
  obtain ⟨f,v⟩ := b.tint
  have g : ∃ A,OneClass 1 (t+1+1) f A := by
    rw [show t+4=1+1+(t+1)+1 by omega] at h b diff v
    rw [show t+2+1=1+1+(t+1) by omega] at full
    exact v.one_class h b (v.moves diff) full
  obtain ⟨A,c⟩ := g
  rw [OneClass] at c
  obtain ⟨i,l,li,c,off⟩ := c
  rw [show t+4=0+1+t+1+1+1 by omega] at h b v
  rw [show t+2+1=0+1+t+1+1 by omega] at full
  rw [show 1+1+(t+1)=0+1+t+1+1 by omega] at off
  obtain ⟨S,sub,high,eq⟩ := c.long_branch (a:=0) h b v full li off
  rw [show 0+1+t+1+1=t+3 by omega] at sub high off
  rw [show 0+1+t+1+1+1=t+4 by omega] at h v
  let T:=(range (2^(t+3))).filter (fun x => f (put i x)≠A)
  have size : T.card+4=2^(t+3) := by
    have e := c.size
    rw [show 1+1+(t+1)=t+3 by omega,groupSize] at e
    simp only [Function.comp_apply] at e
    rw [add_comm,←show ((range (2^(t+3))).filter (fun x => f (put i x)=A)).card=4 from e]
    unfold T
    rw [card_filter_add_card_filter_not,card_range]
  have wide : 64≤2^(t+3) := Nat.pow_le_pow_right (by decide:0<2) (show 6≤t+3 by omega)
  have p : S.Nonempty := card_pos.mp (by omega)
  have joint : ∀ x∈S,∀ y∈T,(2:ℤ)^(t+2)∣z (put i y)-z (put l x) := by
    intro x hx y hy
    obtain ⟨py,ne⟩ := mem_filter.mp hy
    have px:=mem_range.mp (sub hx)
    exact (v.diff (put_lt l px) (put_lt i (mem_range.mp py))).mp
      ((by decide : ∀ a b c:ZMod 2, b≠a → c≠a → b=c) _ _ _ (off _ px) ne)
  have lim := h.double_strip (a:=t+2) (T:=T) li sub (filter_subset _ _) p eq joint
  rw [show t+2+1=t+3 by omega,show t+2+2=t+3+1 by omega] at lim
  have thin := thin_rectangle (a:=t+3) (by omega)
  omega

#print axioms Feasible.penultimate
end Torus.Pencil
