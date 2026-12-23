import TorusFiveSpinCross
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

def Across (c p:ℕ) (G:I→Point) (i:I) :=
  ∀ x:ZMod c,∃j:I,col c (G j)=x ∧ low p (G j)=low p (G i)

theorem base_unique (hc:c.Prime) (odd:2<p) (h:Uniform (c*p) (c^k*p^2) G)
    (cp:(c*c^k).Coprime (p*p^2)) (eq:col c (G i)=col c (G j))
    (l:low p (G i)=low p (G j)) (x:col p (G i)=col p (G j)) : i=j := by
  have H:Uniform (1*c*p) (1*c^k*p^2) G:=by simpa using h
  exact (H.local_stable (by simp) cp Nat.one_pos hc.pos (Tree.prime p).pos
    (rigid_one odd) i j (by rw [one_mul];exact (ZMod.intCast_eq_intCast_iff _ _ _).mp eq) l).2 x

theorem across (hc:c.Prime) (odd:2<p) (h:Uniform (c*p) (c^k*p^2) G)
    (cp:(c*c^k).Coprime (p*p^2)) (eq:col c (G i)=col c (G j))
    (l:low p (G i)=low p (G j)) (w:low c (G i)≠low c (G j)) :
    Across c p G i := by
  have u:=cp.of_dvd (dvd_mul_right c (c^k)) (dvd_mul_right p (p^2))
  rcases spread hc h i with v|v
  · intro x
    let _:Fact c.Prime:=⟨hc⟩
    obtain ⟨y,e⟩:=reach (hc.coprime_iff_not_dvd.mp u) (col c (G i)) x
    obtain ⟨r,a,b⟩:=v y
    rw [Nat.cast_mul] at a b
    refine ⟨r,?_,(ZMod.intCast_eq_intCast_iff _ _ _).mpr (b.of_mul_left _)⟩
    rw [←e]
    simpa [col] using (ZMod.intCast_eq_intCast_iff _ _ c).mpr (a.of_mul_right _)
  obtain ⟨y,e⟩:=reach ((Tree.prime p).coprime_iff_not_dvd.mp u.symm) (col p (G i)) (col p (G j))
  obtain ⟨r,a,b⟩:=v y
  rw [Nat.cast_mul] at a b
  have t:col p (G r)=col p (G j):=by
    rw [←e]
    simpa [col] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr (a.of_mul_left _)
  have z:col c (G r)=col c (G i):=by
    simpa [col] using (ZMod.intCast_eq_intCast_iff _ _ c).mpr (a.of_mul_right _)
  have s:low p (G r)=low p (G i):=(ZMod.intCast_eq_intCast_iff _ _ _).mpr (b.of_mul_left _)
  obtain rfl:=base_unique hc odd h cp (z.trans eq) (s.trans l) t
  exact False.elim (w ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (b.of_mul_right _).symm))

#print axioms across

end
end Torus.Mirror.Spin
