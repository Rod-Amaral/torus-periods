import TorusPrimeCubes

/-! A finite certificate for a reusable pair of input digits. -/
namespace Torus.Short
open Digits Cube
variable {p : ℕ}

def value (t : Array ℕ) (x : ℕ) : ℤ := t[x]?.getD 0

def scale (p : ℕ) (t : Array ℕ) (a b c : ℕ) : ℤ :=
  Nat.gcd (p^4) (Int.gcd (value t b-value t a) (value t c-value t a))

def Test (p : ℕ) (t : Array ℕ) (a b c : ℕ) : Prop :=
  let d := scale p t a b c
  d ∣ value t b-value t a ∧ d ∣ value t c-value t a ∧
  (p:ℤ)^2*d ∣ (p:ℤ)^4*((b:ℤ)-a) ∧ (p:ℤ)^2*d ∣ (p:ℤ)^4*((c:ℤ)-a) ∧
  ¬ (p:ℤ)^2*d ∣ ((b:ℤ)-a)*(value t c-value t a) - ((c:ℤ)-a)*(value t b-value t a)

instance (p : ℕ) (t : Array ℕ) (a b c : ℕ) : Decidable (Test p t a b c) := by
  unfold Test
  infer_instance

structure Table (p : ℕ) where
  data : Array ℕ
  pairs : ∀ a b : Fin (p^2), a ≠ b →
    Cube.factor p a b ∣ value data b-value data a ∧
    ¬ (p:ℤ)^3*Cube.factor p a b ∣ value data b-value data a
  triples : ∀ a b c : Fin (p^2), a < b → b < c → Test p data a b c

variable (C : Table p)
def code (a : ℕ) := value C.data a

theorem product_lift {X Y u v d : ℤ} (hx : X ≡ u [ZMOD (p:ℤ)^2]) (hy : Y ≡ v [ZMOD (p:ℤ)^4])
    (hd : d ∣ (p:ℤ)^4) (hv : d ∣ v) (hu : (p:ℤ)^2*d ∣ (p:ℤ)^4*u) :
    X*Y ≡ u*v [ZMOD (p:ℤ)^2*d] := by
  have dy := (hy.of_dvd hd).dvd_iff.mpr hv
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hy
  rw [Int.modEq_iff_dvd,show u*v-X*Y = (u-X)*Y+(v-Y)*u by ring, hk, mul_right_comm ((p:ℤ)^4)]
  exact dvd_add (mul_dvd_mul (Int.modEq_iff_dvd.mp hx) dy) (dvd_mul_of_dvd_left hu _)

def point (a : Fin (p^2)) : Point := (a.val,code C a.val)

theorem ordered {a b c : Fin (p^2)} (h : a < b) (h' : b < c) :
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^4) (point C a) (point C b) (point C c) := by
  obtain ⟨hb,hc,ib,ic,no⟩ := C.triples a b c h h'
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have hd : scale p C.data a b c ∣ (p:ℤ)^4 := by
    rw [← Int.natCast_pow]
    exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have f := product_lift hx hw hd hc ib
  have g := product_lift hz hy hd hb ic
  rw [e,mul_comm Y Z] at f
  exact no (Int.modEq_iff_dvd.mp (g.symm.trans f))

theorem distinct {a b c : Fin (p^2)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^4) (point C a) (point C b) (point C c) := by
  intro h
  rcases lt_or_gt_of_ne hab with ab|ba
  · rcases lt_or_gt_of_ne hbc with bc|cb
    · exact ordered C ab bc h
    rcases lt_or_gt_of_ne hac with ac|ca
    · exact ordered C ac cb h.swap
    exact ordered C ca ab h.rotate.rotate
  · rcases lt_or_gt_of_ne hac with ac|ca
    · exact ordered C ba ac h.rotate.swap
    rcases lt_or_gt_of_ne hbc with bc|cb
    · exact ordered C bc ca h.rotate
    exact ordered C cb ba h.rotate.rotate.swap

theorem low_block {a b : ℕ} (ha : 2 ≤ a) (hb : 4 ≤ b) {A B C' : Point}
    {i j k : Fin (p^2)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : A.1 ≡ i.val [ZMOD (p:ℤ)^2]) (ay : A.2 ≡ code C i [ZMOD (p:ℤ)^4])
    (bx : B.1 ≡ j.val [ZMOD (p:ℤ)^2]) (by' : B.2 ≡ code C j [ZMOD (p:ℤ)^4])
    (cx : C'.1 ≡ k.val [ZMOD (p:ℤ)^2]) (cy : C'.2 ≡ code C k [ZMOD (p:ℤ)^4]) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^b) A B C' := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have h1 := pow_dvd_pow (p:ℤ) ha
  have h2 := pow_dvd_pow (p:ℤ) hb
  exact distinct C ij ik jk ⟨X,Y,Z,W,(hx.of_dvd h1).trans (bx.sub ax),
    (hy.of_dvd h2).trans (by'.sub ay),(hz.of_dvd h1).trans (cx.sub ax),
    (hw.of_dvd h2).trans (cy.sub ay),e⟩

end Torus.Short
