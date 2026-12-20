import TorusFiveSlots

/-! The shared pair values imply the full lifted obstruction for counts 11,8,6. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ} (G : Band T n) {b c A : K}

def carry (b i : K) := (rep (b+i)-rep b-rep i)/5

theorem carry_eq (b i : K) : 5*carry b i = rep (b+i)-rep b-rep i := by
  apply Int.mul_ediv_cancel'
  apply five_dvd
  simp only [Int.cast_sub,cast_rep]
  ring

def inc (b c A i k : K) (h : ℤ) := Form.next (G.Z (b+i) k) (rep c) (rep A) h

theorem draw (ht : Valid T) (p : Pattern G.val b c A)
    (i k l : K) (u h : ℤ) (e : ((u-carry b i:ℤ):K) = k)
    (v : G.val (b+i) k = c + A*h) (w : G.val (b+i) l = c + A*h) :
    Occurs T (n+1) (G.a+5^(n+1+1)*(1*rep c)) (1*rep A) (G.t+5*rep b)
      (rep i+5*u) (h+5*G.inc b c A i l h) := by
  have he := G.fixed ht p (w.trans v.symm)
  have old := G.occur (b+i) k (u-carry b i) (G.Z (b+i) l) e he
  apply Form.rebase old
  · have eq : rep (b+i)+5*(u-carry b i)=rep b+(rep i+5*u) := by
      linear_combination -(carry_eq b i)
    rw [eq]
  apply Form.resize (by rw [cast_rep];exact p.1)
  rw [cast_rep,cast_rep]
  exact w

theorem no_pattern (ht : Valid T) (p : Pattern G.val b c A) : False := by
  choose x r unit left right using G.positions ht p
  let L : Lift := {
    center i := rep (x i)+carry b i
    radius i := rep (r i)
    left i := G.inc b c A i (x i+(1:ℤ)*r i) (-1)
    right i := G.inc b c A i (x i+2*(1:ℤ)*r i) 1
    middle i := G.inc b c A i (x i) 0
    nz i := by rw [cast_rep];exact unit i
  }
  apply no_exception ht (d:=n+1) (a:=G.a+5^(n+1+1)*(1*rep c))
    (t:=G.t+5*rep b) (b:=1*rep A) (by have := G.le;omega)
    (by rw [one_mul,cast_rep];exact p.1) L
  constructor
  · intro i ni
    have q := (right i ni).1
    have u := G.draw ht p i (x i) (x i) (L.center i) 0
      (by simp [L]) (by simpa using q) (by simpa using q)
    simpa [L,Lift.x0] using u
  constructor
  · intro i a ha
    have u := G.draw ht p i (x i+a*r i) (x i+(1:ℤ)*r i)
      (L.center i+a*L.radius i) (-1)
      (by simp only [L,Int.cast_add,Int.cast_sub,Int.cast_mul,cast_rep];ring)
      (by simpa [sub_eq_add_neg] using left i a ha)
      (by simpa [sub_eq_add_neg] using left i 1 (Or.inl rfl))
    rw [show L.xL i a = rep i+5*(L.center i+a*L.radius i) by unfold Lift.xL Lift.x0;ring]
    exact u
  intro i a ni ha
  have u := G.draw ht p i (x i+2*a*r i) (x i+2*(1:ℤ)*r i)
    (L.center i+2*a*L.radius i) 1
    (by simp only [L,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,cast_rep];ring)
    (by simpa using (right i ni).2 a ha)
    (by simpa using (right i ni).2 1 (Or.inl rfl))
  rw [show L.xR i a = rep i+5*(L.center i+2*a*L.radius i) by unfold Lift.xR Lift.x0;ring]
  exact u

#print axioms no_pattern
end Torus.Five.Profile.Band
