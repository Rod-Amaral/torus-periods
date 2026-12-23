import TorusFiveArborLevelAllThree
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- The selected color has a common output residue, and its points
    see nothing in the designated direction. -/
structure Blank (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (V r:ZMod p):Prop where
  same:∀x<p^(a+1),∀y<p^(a+1),f x=V → f y=V → (p:ℤ)^d∣z y-z x
  clear:∀x<p^(a+1),f x=V → load (a+1) d r z x=0

def Guard (p a t b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (V:ZMod p):Prop:=
  ∀d:ℕ,t<d → d≤t+b → ∀r:ZMod p,r≠0 → ¬Blank p a d z f V r

structure Council (p a t b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p):Prop where
  vote:Vote p (a+1) f (Needs p a t b z f)
  guard:∀U,Solo (Needs p a t b z f) U → ∀V,Majority p (a+1) f V → Guard p a t b z f V

theorem outerBlank (H:Feasible p (a+2) n z) (v:Tint p (a+2) t z f)
    (li:l≠i) (C:Solid p (a+1) (f ∘ put l) W) (ne:W≠V):
    ∃r:F,r≠0 ∧ Blank p a t (child z i) (f ∘ put i) V r:=by
  let r:=(W-V)/(l-i)
  refine ⟨r,div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li),⟨?_,?_⟩⟩
  · intro x hx y hy cx cy
    have q:=(v.diff (put_lt i hx) (put_lt i hy)).mp (cx.trans cy.symm)
    rw [dy H.lip,pow_succ'] at q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp q
  intro x hx e
  have K:=v.count hx (show f (put i x)=V from e) li
    (show W-V=r*(l-i) from (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm)
  rw [solidTotal C] at K
  have Y:mass p (a+1) t z i x r l≤cross (a+1) t r z i x:=
    single_le_sum (f:=mass p (a+1) t z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have L:=load_any (d:=t) H.free (put_lt i hx)
    (show r≠0 from div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li))
  rw [load_step H.lip] at L
  have Z:p*load (a+1) t r (child z i) x=0:=by omega
  exact (mul_eq_zero.mp Z).resolve_left (prime p).ne_zero

theorem Council.agrees (H:Feasible p (a+2) n z) (v:Tint p (a+2) (t+1) z f)
    (P:Council p a t (b+1) (child z i) (f ∘ put i))
    (S:Solo (Needs p a t (b+1) (child z i) (f ∘ put i)) U)
    (M:Majority p (a+1) (f ∘ put i) V) (C:Solid p (a+1) (f ∘ put l) W):V=W:=by
  by_cases e:l=i
  · subst l;exact M.unique C.many
  by_contra g
  obtain ⟨r,R,B⟩:=outerBlank H v e C (Ne.symm g)
  exact P.guard U S V M (t+1) (by omega) (by omega) r R B

#print axioms Council.agrees

end Depth

end Torus.Pencil.Arbor
