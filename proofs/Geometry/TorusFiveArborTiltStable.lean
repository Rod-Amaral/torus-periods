import TorusFiveArborTiltLinear
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

/-- A measurement is determined by any half of a nonempty selection. -/
def Stable (m:ℕ) (f:ι→Point) (V:Finset ι) (h:Finset ι→α):Prop:=
  ∀u v:ℤ→ℤ,Local m u → Local m v →
    (pick m u f V).Nonempty →
    (pick m u f V).card ≤ 2*(pick m u f V ∩ pick m v f V).card →
    h (pick m u f V)=h (pick m v f V)

noncomputable def outputs (m:ℕ) [NeZero m] (u:ℤ→ℤ):Finset (ZMod m):=
  univ.filter fun x=>∃y:ℤ,(u y:ZMod m)=x

def Flat (m:ℕ) (u:ℤ→ℤ):Prop:=∀x y,u x ≡ u y [ZMOD m]

theorem first_change (A:¬Flat (p^a) u):∃d<a,Flat (p^d) u ∧ ¬Flat (p^(d+1)) u:=by
  induction a with
  | zero=>exact (A (fun x y=>by simp [Int.modEq_iff_dvd])).elim
  | succ a ih=>
    by_cases E:Flat (p^a) u
    · exact ⟨a,Nat.lt_succ_self a,E,A⟩
    obtain ⟨d,l,H,B⟩:=ih E
    exact ⟨d,by omega,H,B⟩

theorem smaller [NeZero m] (Q:ℤ→Prop) (x y:ℤ)
    (X:Q x) (Y:¬Q y) (K:∀s t,u s ≡ u t [ZMOD m] → (Q s ↔ Q t)):
    (outputs m (fun z=>if Q z then u z else u x)).card<(outputs m u).card:=by
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨z,eq⟩:=(mem_filter.mp hl).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    dsimp only at eq
    split at eq
    · exact ⟨z,eq⟩
    exact ⟨x,eq⟩
  intro L
  obtain ⟨z,eq⟩:=(mem_filter.mp (L (show (u y:ZMod m)∈outputs m u from
    mem_filter.mpr ⟨mem_univ _,y,rfl⟩))).2
  apply Y
  dsimp only at eq
  split at eq
  next hz=>exact (K _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp eq)).mp hz
  exact (K _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp eq)).mp X

theorem combine (hp:p.Prime) (U:Local (p^a) u) (Q:ℤ→Prop)
    (F:Flat (p^d) u) (K:∀s t,u s ≡ u t [ZMOD ↑(p^(d+1):ℕ)] → (Q s ↔ Q t)) (x:ℤ):
    Local (p^a) (fun z=>if Q z then u z else u x):=by
  intro n D s t E
  obtain ⟨b,le,rfl⟩:=(Nat.dvd_prime_pow hp).mp D
  by_cases L:b≤d
  · have H (i j:ℤ):u i ≡ u j [ZMOD ↑(p^b:ℕ)]:=(F i j).of_dvd
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ L))
    dsimp only
    split <;> split <;> exact H _ _
  have B:=U _ D s t E
  have C:=K s t (B.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (show d+1≤b by omega))))
  simp only [C]
  split
  · exact B
  exact .refl _

#print axioms combine

end Rigid

end Torus.Projection
