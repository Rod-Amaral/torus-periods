import TorusCubeDigits

/-! Read any specified initial nonzero coefficient of a lifted difference. -/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def Head (d : ℕ) (X : ℤ) (x : F) : Prop :=
  ∃ w : ℤ, X = (p:ℤ)^d*w ∧ (w:F) = x

namespace Head
variable {d n i j k l : ℕ} {X Y Z W : ℤ} {x y z w : ZMod p}

theorem plain {a : ℤ} (ha : (a:F) = x) : Head d ((p:ℤ)^d*a) x := ⟨a,rfl,ha⟩

theorem lift {a : ℤ} (h : Head d a x) (eq : X ≡ a [ZMOD (p:ℤ)^n]) (hd : d < n) :
    Head d X x := by
  obtain ⟨v,hv,hf⟩ := h
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp (eq.symm.of_dvd (pow_dvd_pow _ (show d+1 ≤ n by omega)))
  exact ⟨v+p*b,by rw [pow_succ] at hb; linear_combination hb + hv,by simp [hf]⟩

theorem early (h : Head n X x) (lt : d < n) : Head d X (0:F) := by
  obtain ⟨v,rfl,_⟩ := h
  obtain ⟨k,hk⟩ := (pow_dvd_pow (p:ℤ) (show d+1 ≤ n by omega))
  exact ⟨p*k*v,by rw [hk,pow_succ]; ring,by simp⟩

theorem nonzero (h : Head d X x) (hx : x ≠ 0) : ¬(p:ℤ)^(d+1) ∣ X := by
  obtain ⟨v,rfl,hv⟩ := h
  rw [pow_succ]
  intro hd
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Tree.prime p).ne_zero
  obtain ⟨w,hw⟩ := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero d hp) hd
  rw [hw] at hv
  exact hx (by simp [← hv])

theorem det (hx : Head i X x) (hy : Head j Y y) (hz : Head k Z z) (hw : Head l W w)
    (degree : i+l=j+k) (e : X*W=Y*Z) : x*w=y*z := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  obtain ⟨c,rfl,rfl⟩ := hz
  obtain ⟨d,rfl,rfl⟩ := hw
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Tree.prime p).ne_zero
  rw [mul_mul_mul_comm,mul_mul_mul_comm ((p:ℤ)^j),← pow_add,← pow_add,degree] at e
  have h := mul_left_cancel₀ (pow_ne_zero _ hp) e
  simpa only [Int.cast_mul] using congrArg (fun t : ℤ => (t:F)) h

end Head

def word (i x : F) : ℤ := i.val + (p:ℤ)*x.val
def Design.out (D : Design p) (i x : F) : ℤ :=
  (i^2).val + (p:ℤ)^2*((D.G i x).val + (p:ℤ)*(D.J i x).val)
def Design.point (D : Design p) (i x : F) : Point := (word i x,D.out i x)

variable {i j x y : ZMod p} {X Y : ℤ}
theorem in0 (hx : X ≡ word j y - word i x [ZMOD (p:ℤ)^2]) : Head 0 X (j-i) :=
  Head.lift ⟨_,by rw [pow_zero,one_mul],by simp [word]⟩ hx (by decide)

theorem in1 (hx : X ≡ word i y - word i x [ZMOD (p:ℤ)^2]) : Head 1 X (y-x) := by
  apply Head.lift _ hx (by decide)
  exact ⟨(y.val:ℤ)-x.val,by unfold word; ring,by simp⟩

namespace Design
variable {D : Design p}

theorem out0 (hy : Y ≡ D.out j y-D.out i x [ZMOD (p:ℤ)^4]) : Head 0 Y (j^2-i^2) :=
  Head.lift ⟨_,by rw [pow_zero,one_mul],by simp [out]⟩ hy (by decide)

theorem out2 (eq : i^2 = j^2) (hy : Y ≡ D.out j y-D.out i x [ZMOD (p:ℤ)^4]) :
    Head 2 Y (D.G j y-D.G i x) := by
  apply Head.lift _ hy (by decide)
  refine ⟨(D.G j y).val + (p:ℤ)*(D.J j y).val - ((D.G i x).val + (p:ℤ)*(D.J i x).val),?_,by simp⟩
  unfold out; rw [eq]; ring

theorem out3 (eq : D.G i x = D.G i y) (hy : Y ≡ D.out i y-D.out i x [ZMOD (p:ℤ)^4]) :
    Head 3 Y (D.J i y-D.J i x) := by
  apply Head.lift _ hy (by decide)
  exact ⟨((D.J i y).val:ℤ)-(D.J i x).val,by unfold out; rw [eq]; ring,by simp⟩

end Design
end Torus.Cube
