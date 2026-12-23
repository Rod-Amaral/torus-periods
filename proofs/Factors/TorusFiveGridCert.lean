import TorusTransferRows

/-! A determinant certificate for point sets at arbitrary positive widths and heights. -/
namespace Torus.GridCert
open Torus.Digits
variable {m n t : ℕ} {A B C : Point}

def clears (m n : ℕ) (A B C : Point) : Bool :=
  let q := Int.gcd ((n:ℤ)*(B.1-A.1)) ((n:ℤ)*(C.1-A.1))
  let r := Int.gcd ((m:ℤ)*(B.2-A.2)) ((m:ℤ)*(C.2-A.2))
  let d := Nat.gcd (m*n) (Nat.gcd q r)
  ((B.1-A.1)*(C.2-A.2)-(C.1-A.1)*(B.2-A.2)) % (d:ℤ) != 0

theorem product {d X Y x y : ℤ} (hb : d ∣ (m:ℤ)*n)
    (hx : d ∣ (n:ℤ)*x) (hy : d ∣ (m:ℤ)*y) (u : X ≡ x [ZMOD m]) (v : Y ≡ y [ZMOD n]) :
    X*Y ≡ x*y [ZMOD d] := by
  rw [Int.modEq_iff_dvd] at u v ⊢
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb'⟩ := v
  rw [show x*y-X*Y = n*x*b + m*y*a - m*n*(a*b) by
    rw [show X = x-m*a by omega,show Y = y-n*b by omega]
    ring]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
    (dvd_mul_of_dvd_left hb _)

theorem excludes (ok : clears m n A B C) : ¬Flat (m:ℤ) (n:ℤ) A B C := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  let q := Int.gcd ((n:ℤ)*(B.1-A.1)) ((n:ℤ)*(C.1-A.1))
  let r := Int.gcd ((m:ℤ)*(B.2-A.2)) ((m:ℤ)*(C.2-A.2))
  let d := Nat.gcd (m*n) (Nat.gcd q r)
  have dn : (d:ℤ) ∣ (m:ℤ)*n := by
    rw [← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have dq : (d:ℤ) ∣ (q:ℤ) := Int.natCast_dvd_natCast.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have dr : (d:ℤ) ∣ (r:ℤ) := Int.natCast_dvd_natCast.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have h := product dn (dq.trans (Int.gcd_dvd_left _ _)) (dr.trans (Int.gcd_dvd_right _ _)) hx hw
  have g := product dn (dq.trans (Int.gcd_dvd_right _ _)) (dr.trans (Int.gcd_dvd_left _ _)) hz hy
  rw [e,mul_comm Y Z] at h
  have zero := Int.modEq_iff_dvd.mp (g.symm.trans h)
  exact (bne_iff_ne.mp ok) (Int.emod_eq_zero_of_dvd zero)

def pt (T : Array Point) (i : Fin t) := T[i.val]?.getD (0,0)

def valid (m n t : ℕ) (T : Array Point) : Bool :=
  (List.finRange t).all fun i => (List.finRange t).all fun j => !decide (i < j) ||
    (List.finRange t).all fun k => !decide (j < k) || clears m n (pt T i) (pt T j) (pt T k)

theorem cert {T : Array Point} (ok : valid m n t T) : HasCap m n t := by
  have check {i j k : Fin t} (ij : i < j) (jk : j < k) :
      ¬Flat (m:ℤ) (n:ℤ) (pt T i) (pt T j) (pt T k) := by
    apply excludes
    have h := List.all_eq_true.mp ok i (List.mem_finRange _)
    have h' := List.all_eq_true.mp h j (List.mem_finRange _)
    simp only [decide_eq_true ij, Bool.not_true, Bool.false_or] at h'
    have h'' := List.all_eq_true.mp h' k (List.mem_finRange _)
    simpa [jk] using h''
  refine ⟨pt T,?_⟩
  intro i j k ij ik jk line
  obtain ⟨r,s,l,u,rx,ry,sx,sy⟩ := line
  have flat : Flat (m:ℤ) (n:ℤ) (pt T i) (pt T j) (pt T k) :=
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
end Torus.GridCert
