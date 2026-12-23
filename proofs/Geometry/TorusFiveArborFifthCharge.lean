import TorusFiveArborFifthTwo
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Fifth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def early (z:ℕ→ℤ) (i l k:T):ℕ:=
  ∑y∈range (3^4),if z (put l y)≡base z i k [ZMOD (3:ℤ)^5] then (0:ℕ) else 1

theorem Two.pos (E:Two z i l k u r):0<early z i l k:=by
  obtain ⟨y,hy,N⟩:=E.different
  unfold early
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hy))
  rw [ite_eq_right N]
  decide

theorem Two.charge (E:Two z i l k u r) (S:s≠0) (N:s≠r)
    (e:v=k ∨ v=u) (hx:x<3^3):
    early z i l k ≤cross 4 4 s z i (put v x):=by
  rw [cross]
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
  apply sum_le_sum
  intro y hy
  by_cases h:z (put l y)≡base z i k [ZMOD (3:ℤ)^5]
  · rw [ite_eq_left h];exact Nat.zero_le _
  rw [ite_eq_right h]
  obtain ⟨a,A,B,U⟩:=E.hit (mem_range.mp hy) h
  have P:∀x y z:T,x≠0 → y≠0 → z≠0 → y≠x → z≠x → y=z:=by decide
  have :=P _ _ _ E.D.nr S A N B
  subst a
  exact (ite_eq_left ⟨E.li,U v e x hx⟩).ge

theorem Two.tally (E:Two z i l k u r) (hx:x<3^3):
    81≤early z i l k+laterSum 2 4 5 z i (put k x):=by
  apply le_trans _ (Nat.add_le_add_left (future_sum 2 z i l 4 5 (put k x)) _)
  unfold early
  rw [←sum_add_distrib]
  apply le_trans (show 81≤∑_∈range (3^4),1 by simp)
  apply sum_le_sum
  intro y _
  split_ifs with h
  · rw [zero_add]
    exact future_pos E.li ((E.D.fixed hx).trans h.symm)
  exact Nat.le_add_right _ _

theorem Two.thin (E:Two z i l k u r) (N:s≠0) (hx:x<3^3):
    load 3 1 s (panel z i k) x<9:=by
  by_cases B:s=r
  · subst s;exact lt_of_le_of_lt (E.D.low hx) (by decide)
  have A:=E.charge N B (.inl rfl) hx
  have L:=load_any (d:=4) E.D.H.free (put_lt i (put_lt k hx)) N
  change load 5 4 s z (pt3 i k x)≤3^4 at L
  rw [E.D.flow4 hx] at L
  have:=E.pos
  norm_num at L
  omega

#print axioms Two.tally
#print axioms Two.thin

end Fifth

end Torus.Pencil.Trio.Reach
