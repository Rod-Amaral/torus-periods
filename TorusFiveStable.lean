import TorusFiveRowPrefix

/-! If two blocks have constant output modulo 25 and each third digit depends
    only on its row, then the two following digits are also fixed along each row. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x u : K} {a : ℤ}

structure Stable (G : Band T 0) where
  B : K → K
  C : K → K
  D : K → K → ℤ
  eq : ∀ i k, G.Z i k = rep (G.A i)+5*rep (B i)+25*rep (C i)+125*D i k

namespace Band
variable (G : Band T 0) {H : Band T 0}

theorem prepare (ht : Valid T) (diff : (H.t:K) ≠ G.t) (same : H.a=G.a)
    (f : G.EvenRows) (varies : G.Changes) (other : H.Changes) : Nonempty (Stable G) := by
  choose B Z hz using G.next_row ht f varies
  have third (i : K) : ∃ c : K, ∃ d : K → ℤ, ∀ k, Z i k=rep c+5*d k := by
    obtain ⟨j,hj⟩ := other (G.A i)
    let R : Slice T 2 univ := {
      le := by decide
      idx := G.idx i
      inj := G.inj i
      Z := Z i
      dx := G.horiz i
      dy := fun k _ l _ => by
        rw [G.vert,hz i k,hz i l]
        ring
    }
    exact row_fixed ht R (div_ne_zero (sub_ne_zero.mpr hj) (sub_ne_zero.mpr diff))
      (fun k => G.across_two diff same f i k j)
  choose C D hd using third
  exact ⟨B,C,D,fun i k => by rw [hz,hd];ring⟩

theorem changes (ht : Valid T) (ne : u ≠ x) (h : same T 0 x a)
    (p : same T 0 u a) (f : (sectionOf h (by decide)).EvenRows) :
    (sectionOf h (by decide)).Changes := by
  let R := sectionOf h (by decide)
  intro c
  by_contra! fix
  have all : same T 1 x (a+25*rep c) := by
    intro i k
    obtain ⟨v,hv⟩ := five_dvd (R.Z i k-rep c) (by
      rw [Int.cast_sub,cast_rep]
      exact sub_eq_zero.mpr ((f i k).trans (fix i)))
    change ((T (R.idx i k)).val:ℤ) ≡ a+25*rep c [ZMOD 125]
    rw [R.code,show R.a=a from rfl]
    exact Int.modEq_iff_dvd.mpr ⟨-v,by linear_combination -25*hv⟩
  apply ne (unique125 ht all _)
  intro i k
  exact (p i k).trans (Int.modEq_iff_dvd.mpr ⟨rep c,by ring⟩)

#print axioms prepare
#print axioms changes
end Band

namespace Stable
variable {G : Band T 0} (P : Stable G)

def last (i : K) : Terminal T where
  idx := G.idx i
  W := P.D i
  dx := G.horiz i
  dy := fun k l => by rw [G.vert,P.eq,P.eq];ring

include P in
theorem reject (ht : Valid T) (i s : K) (out : ∀ k, Outside T (G.idx i k) 3 s) : False :=
  (P.last i).no_outside ht out

end Stable
end Torus.Five.Profile
