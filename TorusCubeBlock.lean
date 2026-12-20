import TorusCubeHead

/-! No three two-digit words admit collinear lifts. -/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

open Digits
namespace Design
variable (D : Design p) {i j k x y z : ZMod p}

theorem one_column (i : F) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^4) (D.point i x) (D.point i y) (D.point i z) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have E := Head.det (in1 hx) (out2 rfl hy) (in1 hz) (out2 rfl hw) rfl e
  obtain ⟨a,b⟩ := D.g_flat xy xz yz E
  exact D.j_flat xy xz yz a b (Head.det (in1 hx) (out3 a hy) (in1 hz) (out3 b hw) rfl e)

theorem two_columns (ij : i ≠ j) (xy : x ≠ y) (z : F) :
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^4) (D.point i x) (D.point i y) (D.point j z) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have Y2 := out2 rfl hy
  have E := Head.det (in1 hx) (Y2.early (show 1 < 2 by decide)) (in0 hz) (out0 hw) rfl e
  rw [zero_mul] at E
  have sq := (sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr xy.symm))).symm
  have W2 := out2 sq hw
  have G := Head.det (in1 hx) Y2 (in0 hz) (W2.early (show 1 < 2 by decide)) rfl e
  rw [mul_zero] at G
  have ge := (sub_eq_zero.mp ((mul_eq_zero.mp G.symm).resolve_right (sub_ne_zero.mpr ij.symm))).symm
  exact D.j_cross ij sq xy ge z (Head.det (in1 hx) (out3 ge hy) (in0 hz) W2 rfl e)

theorem three_columns (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x y z : F) :
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^4) (D.point i x) (D.point j y) (D.point k z) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have E := Head.det (in0 hx) (out0 hy) (in0 hz) (out0 hw) rfl e
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ij.symm)
    (sub_ne_zero.mpr ik.symm)) (sub_ne_zero.mpr jk.symm)) (by linear_combination E)

theorem block (ij : (i,x) ≠ (j,y)) (ik : (i,x) ≠ (k,z)) (jk : (j,y) ≠ (k,z)) :
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^4) (D.point i x) (D.point j y) (D.point k z) := by
  intro h
  by_cases a : i = j
  · subst j
    have xy : x ≠ y := fun e => ij (Prod.ext rfl e)
    by_cases b : i = k
    · subst k
      exact D.one_column i xy (fun e => ik (Prod.ext rfl e)) (fun e => jk (Prod.ext rfl e)) h
    exact D.two_columns b xy z h
  by_cases b : i = k
  · subst k
    exact D.two_columns a (fun e => ik (Prod.ext rfl e)) y h.swap
  by_cases c : j = k
  · subst k
    exact D.two_columns (Ne.symm a) (fun e => jk (Prod.ext rfl e)) x h.rotate
  exact D.three_columns a b c x y z h

theorem same_pair (i : F) (xy : x ≠ y) :
    (p:ℤ) ∣ D.out i y-D.out i x ∧ ¬(p:ℤ)^4 ∣ D.out i y-D.out i x := by
  have h2 := out2 (i:=i) (x:=x) (y:=y) (D:=D) rfl (Int.ModEq.refl _)
  constructor
  · obtain ⟨v,hv,_⟩ := h2
    rw [hv]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  by_cases eq : D.G i x = D.G i y
  · exact (out3 eq (Int.ModEq.refl _)).nonzero (D.j_sep xy eq)
  exact fun h => h2.nonzero (sub_ne_zero.mpr (Ne.symm eq))
    ((pow_dvd_pow _ (show 3 ≤ 4 by decide)).trans h)

theorem other_pair (ij : i ≠ j) (x y : F) :
    ¬(p:ℤ)^3 ∣ D.out j y-D.out i x := by
  by_cases eq : i^2 = j^2
  · exact (out2 eq (Int.ModEq.refl _)).nonzero (D.g_sep ij eq x y)
  have h0 := out0 (i:=i) (j:=j) (x:=x) (y:=y) (D:=D) (Int.ModEq.refl _)
  exact fun h => h0.nonzero (sub_ne_zero.mpr (Ne.symm eq))
    ((pow_dvd_pow _ (show 1 ≤ 3 by decide)).trans h)

end Design
#print axioms Design.block
end Torus.Cube
