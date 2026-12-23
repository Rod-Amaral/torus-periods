import TorusFiveStackCount
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


theorem rigid_one [Fact p.Prime] (odd:2<p) : Rigid 1 1 p := by
  intro I _ f h
  rw [one_mul,one_mul] at h
  let e := (Fintype.equivFinOfCardEq h.1).symm
  have cap:Cap p (p^2) (f ∘ e) := fun _ _ _ a b c =>
    h.2 _ _ _ (e.injective.ne a) (e.injective.ne b) (e.injective.ne c)
  constructor
  · intro i r
    obtain ⟨j,rfl⟩:=e.surjective i
    obtain ⟨k,x,z⟩:=prime_send cap j r
    exact ⟨e k,by simp [Int.ModEq],z,x⟩
  · intro i j _ _
    simp [Same,Int.ModEq]
  intro i j _ y x
  obtain ⟨v,rfl⟩:=e.surjective i
  obtain ⟨w,rfl⟩:=e.surjective j
  exact congrArg e (prime_unique odd cap x y)

theorem Rigid.maximum_iff [Fact p.Prime] (s:Rigid a b p) (ha:0<a) (hb:0<b)
    (odd:2<p) (co:(a*b).Coprime p) :
    tau (a*p) (b*p^2)=2*(a*p) ↔ tau a b=2*a ∧ 2*a≤p := by
  have hp:=(Tree.prime p).pos
  have c:=co.mul_right (co.pow_right 2)
  constructor
  · intro eq
    have e:= tau_spec (Nat.mul_pos ha hp) (Nat.mul_pos hb (Nat.pow_pos hp (n:=2)))
    rw [eq] at e
    obtain ⟨f,cap⟩:=e
    have h:Uniform (a*p) (b*p^2) f:=⟨Fintype.card_fin _,cap⟩
    exact ⟨le_antisymm (tau_bound _ _) (le_tau ha (h.slice c ha hp 0).mass),
      (s h).bound h c ha odd⟩
  rintro ⟨eq,big⟩
  have e:=Transfer.product a b 1 2 0 Nat.one_pos ha hb co
    (by simpa only [eq,zero_add,pow_one] using big) (by rw [pow_one];exact prime_full odd) (p:=p)
  rw [pow_one,eq] at e
  exact e.trans (by ring)

#print axioms rigid_one
#print axioms Rigid.maximum_iff
end Torus.Stack
