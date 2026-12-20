import TorusTransferRows

/-! A short integer certificate for explicit caps when the width divides the height. -/
namespace Torus.BinaryCases
open Torus.Digits
variable {m b t : ℕ} {A B C : Point}

def clears (m b : ℕ) (A B C : Point) : Bool :=
  let d := Nat.gcd b (Int.gcd (B.2-A.2) (C.2-A.2))
  ((B.1-A.1)*(C.2-A.2)-(C.1-A.1)*(B.2-A.2)) % ((m:ℤ)*d) != 0

theorem product (m b : ℕ) {d X Y x y : ℤ} (hb : d ∣ (b:ℤ)) (hy : d ∣ y)
    (u : X ≡ x [ZMOD m]) (v : Y ≡ y [ZMOD (m:ℤ)*b]) :
    X*Y ≡ x*y [ZMOD (m:ℤ)*d] := by
  rw [Int.modEq_iff_dvd] at u v ⊢
  rw [show x*y-X*Y=(x-X)*y+X*(y-Y) by ring]
  exact dvd_add (mul_dvd_mul u hy) (dvd_mul_of_dvd_right
    ((mul_dvd_mul_left _ hb).trans v) _)

theorem excludes (ok : clears m b A B C) :
    ¬Flat (m:ℤ) ((m:ℤ)*b) A B C := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  let d := Nat.gcd b (Int.gcd (B.2-A.2) (C.2-A.2))
  have db : (d:ℤ) ∣ (b:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have dg : (d:ℤ) ∣ (Int.gcd (B.2-A.2) (C.2-A.2):ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h := product m b db (dg.trans (Int.gcd_dvd_right _ _)) hx hw
  have g := product m b db (dg.trans (Int.gcd_dvd_left _ _)) hz hy
  rw [e,mul_comm Y Z] at h
  have zero := Int.modEq_iff_dvd.mp (g.symm.trans h)
  exact (bne_iff_ne.mp ok) (Int.emod_eq_zero_of_dvd zero)

def pt (T : Array Point) (i : Fin t) := T[i.val]?.getD (0,0)

def valid (m b t : ℕ) (T : Array Point) : Bool :=
  (List.finRange t).all fun i => (List.finRange t).all fun j => !decide (i < j) ||
    (List.finRange t).all fun k => !decide (j < k) || clears m b (pt T i) (pt T j) (pt T k)

theorem cert {T : Array Point} (ok : valid m b t T) : HasCap m (m*b) t := by
  have check {i j k : Fin t} (ij : i < j) (jk : j < k) :
      ¬Flat (m:ℤ) ((m:ℤ)*b) (pt T i) (pt T j) (pt T k) := by
    apply excludes
    have h := List.all_eq_true.mp ok i (List.mem_finRange _)
    have h' := List.all_eq_true.mp h j (List.mem_finRange _)
    simp only [decide_eq_true ij, Bool.not_true, Bool.false_or] at h'
    have h'' := List.all_eq_true.mp h' k (List.mem_finRange _)
    simpa [jk] using h''
  refine ⟨pt T,?_⟩
  intro i j k ij ik jk line
  obtain ⟨r,s,l,u,rx,ry,sx,sy⟩ := line
  rw [Nat.cast_mul] at ry sy
  have flat : Flat (m:ℤ) ((m:ℤ)*b) (pt T i) (pt T j) (pt T k) :=
    ⟨r*l,r*u,s*l,s*u,rx.symm,ry.symm,sx.symm,sy.symm,by ring⟩
  rcases lt_or_gt_of_ne ij with a|a
  · rcases lt_or_gt_of_ne jk with b|b
    · exact check a b flat
    rcases lt_or_gt_of_ne ik with c|c
    · exact check c b flat.swap
    exact check c a flat.rotate.rotate
  rcases lt_or_gt_of_ne ik with b|b
  · exact check a b flat.rotate.swap
  rcases lt_or_gt_of_ne jk with c|c
  · exact check c b flat.rotate
  exact check c a flat.swap.rotate

#print axioms cert
end Torus.BinaryCases
