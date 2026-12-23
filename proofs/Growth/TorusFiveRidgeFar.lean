import TorusFiveRidgeRay
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable {F:Board q a b t} {i j k:Fin t}

open Fair (baseEq firstDiff ray digitEq dig twin)
variable [Fact q.Prime]

theorem unique (odd:2<q) (hi:F.Solid (i,x)) (hj:F.Solid (j,x)) (eq:F.e (i,x)=F.e (j,x)) :
    i=j := by
  let T : Finset (Fin t) := {i,j}
  have same (l) (hl:l∈T) (u) : F.E (l,x,u)=F.e (j,x) := by
    simp [T] at hl
    rcases hl with rfl|rfl
    · exact (hi u).trans eq
    exact hj u
  have H : F.holds x T (q^b) := by
    intro l hl u m hm v
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp ((same l hl u).trans (same m hm v).symm)
  exact card_le_one.mp (leaf odd H) _ (by simp [T]) _ (by simp [T])

theorem outer {s r:ℤ} {z:ZMod q → ℤ}
    (ne:¬r ≡ s [ZMOD (q^b:ℕ)]) (same:∀ w,z w ≡ z 0 [ZMOD (q^b:ℕ)])
    (avoid:∀ w, ¬ Line q n (loc u s) (loc v r) (loc w (z w))) :
    ∃ d≤b, r ≡ s [ZMOD (q^d:ℕ)] ∧ ¬ z 0 ≡ s [ZMOD (q^d:ℕ)] := by
  obtain ⟨d,h,e,g⟩ := firstDiff ne
  refine ⟨d,h.le,e,fun hit => ?_⟩
  let c := (v-u)/(dig q (q^d) r-dig q (q^d) s)
  let w := u+(dig q (q^d) (z 0)-dig q (q^d) s)*c
  apply avoid w
  apply ray (c:=c) e ((baseEq h.le (same w)).trans hit)
  · unfold c;field_simp [sub_ne_zero.mpr g]
  rw [digitEq (Fact.out:q.Prime).pos h (same w)]
  exact add_sub_cancel_left _ _

def Board.Out (F:Board q a b t) (P Q R:Row t) :=
  ∃ d≤b, F.h (pos Q 0) ≡ F.h (pos P 0) [ZMOD (q^d:ℕ)] ∧
    ¬F.h (pos R 0) ≡ F.h (pos P 0) [ZMOD (q^d:ℕ)]

theorem far (odd:2<q) (hxy:x≠y) (hne:i≠j) (hi:F.Solid (i,x)) (hj:F.Solid (j,x))
    (hy:F.Solid (i,y)) (s:F.S (i,x,u)=F.S (j,x,v)) :
    F.Out (i,x) (j,x) (i,y) := by
  have no (w:ZMod q) : ¬ Line q (q^(b+1)) (loc u (F.h (i,x,u)))
      (loc v (F.h (j,x,v))) (loc w (F.h (i,y,w))) := by
    intro L
    exact (F.ok (i,x,u) (j,x,v) (i,y,w) (by simp [hne]) (by simp [hxy])
      (by simp [Ne.symm hne]) (twin s) L).2.1 rfl
  have neq : ¬ F.h (j,x,v) ≡ F.h (i,x,u) [ZMOD (q^b:ℕ)] := by
    intro e
    exact hne (unique odd hi hj ((hi u).symm.trans
      (((ZMod.intCast_eq_intCast_iff _ _ _).mpr e.symm).trans (hj v))))
  have sam (w) : F.h (i,y,w) ≡ F.h (i,y,0) [ZMOD (q^b:ℕ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (hy w)
  obtain ⟨d,l,e,r⟩ := outer neq sam no
  have c := baseEq l ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hi u))
  have a := baseEq l ((ZMod.intCast_eq_intCast_iff _ _ _).mp (hj v))
  exact ⟨d,l,a.symm.trans (e.trans c),fun h => r (h.trans c.symm)⟩

variable {P Q R V:Row t}

theorem Board.Out.apart (h:F.Out P Q R) : F.e R≠F.e P := by
  obtain ⟨d,l,_,r⟩ := h
  exact fun e => r (baseEq l ((ZMod.intCast_eq_intCast_iff _ _ _).mp e))

theorem Board.Out.other (h:F.Out P Q R) (e:F.e Q=F.e V) : F.Out P V R := by
  obtain ⟨d,l,c,r⟩ := h
  exact ⟨d,l, (baseEq l ((ZMod.intCast_eq_intCast_iff _ _ _).mp e.symm)).trans c,r⟩

theorem near (e:F.e P=F.e Q) (r:F.e R≠F.e P) : F.Out P Q R :=
  ⟨b,le_rfl,(ZMod.intCast_eq_intCast_iff _ _ _).mp e.symm,fun h =>
    r ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)⟩

theorem Board.Out.line (h:F.Out P Q R) (p:F.Solid P) (qs:F.Solid Q) (r:F.Solid R) (u w) :
    Line q (q^(b+1)) (loc u (F.h (pos P u))) (loc u (F.h (pos Q u)))
      (loc w (F.h (pos R w))) := by
  obtain ⟨d,l,e,g⟩ := h
  have step {C:Row t} (s:F.Solid C) (v) : F.h (pos C v) ≡ F.h (pos C 0) [ZMOD (q^d:ℕ)] :=
    baseEq l ((ZMod.intCast_eq_intCast_iff _ _ _).mp (s v))
  exact chase ((step qs u).trans (e.trans (step p u).symm))
    (fun k => g ((step r w).symm.trans (k.trans (step p u))))

#print axioms far
end Torus.Duplex.Ridge
