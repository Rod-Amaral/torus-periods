import TorusFiveLayer

/-! Two input digits determine the next two output digits within each selected group. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

def rep (a : K) : ℤ := a.val
@[simp] theorem cast_rep (a : K) : (rep a : K) = a := by
  simp [rep]

theorem five_dvd (z : ℤ) (e : (z:K) = 0) : (5:ℤ) ∣ z :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp e

structure Core (T : Data) extends Layer T where
  cell : K → K → Finset I
  B : K → K
  C : K → K → K
  incl : ∀ i j, cell i j ⊆ pts
  loc : ∀ i j, ∀ x ∈ cell i j, ∃ k : ℤ, (x.val:ℤ) = rep i + 5*(rep j+5*k)
  code : ∀ i j, ∀ x ∈ cell i j, ∃ w : ℤ, Z x = rep (B i) + 5*rep (C i j)+25*w

namespace Core
variable (G : Core T)
def heavy (i : K) := ∀ j, 2 ≤ (G.cell i j).card

theorem occupied (i j : K) (hi : G.heavy i) : (G.cell i j).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hi j))

theorem dis {i j l : K} (ne : j ≠ l) : Disjoint (G.cell i j) (G.cell i l) := by
  apply disjoint_left.mpr
  intro x hj hl
  obtain ⟨k,ek⟩ := G.loc i j x hj
  obtain ⟨m,em⟩ := G.loc i l x hl
  have eq : rep j+5*k = rep l+5*m := by omega
  have h := congrArg (Int.cast (R:=K)) eq
  have q : (5:K) = 0 := by decide
  exact ne (by simpa [q] using h)

theorem inner (last : G.d = 3) (rich : ∀ i, G.heavy i) (i s t : K) : ∃ V : View T, V.regular ∧
    ∀ j, G.C i j = s*j+t → 2 ≤ (V.col j).card := by
  let b := rep (G.B i) - rep s * rep i + 5*rep t
  have hs : s.val < 5^1 := ZMod.val_lt s
  refine ⟨G.toLayer.view (j:=1) (by decide) hs (rep i) b,Or.inr last,?_⟩
  intro j eq
  refine (rich i j).trans (card_le_card ?_)
  intro x hx
  obtain ⟨k,hk⟩ := G.loc i j x hx
  obtain ⟨m,hm⟩ := G.code i j x hx
  have de := five_dvd (rep (G.C i j) - rep s*rep j - rep t) (by
    simp only [Int.cast_sub,Int.cast_mul,cast_rep,eq]
    ring)
  obtain ⟨r,hr⟩ := de
  have q : (5:K) = 0 := by decide
  apply G.toLayer.select (j:=1) (by decide) hs (rep i) b (G.incl _ _ hx) (q:=rep j+5*k)
  · rw [hk];ring
  · refine ⟨m-rep s*k+r,?_⟩
    change G.Z x - rep s * (x.val:ℤ)-b = _
    rw [hk,hm]
    unfold b
    linear_combination 5*hr
  simp [q]

#print axioms inner
end Core
end Torus.Five
