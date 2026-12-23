import TorusFiveQuadPeriod
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

def band (m b x:ℕ) := b*x/m

structure Near (m b d x y:ℕ) : Prop where
  room : band m b x=band m b y
  same : x≡y [MOD d]

theorem Near.diff (h:Near m b d x y) :
    (↑(b*y%m):ℤ)-↑(b*x%m)=b*((y:ℤ)-x):=by
  have e:b*x/m=b*y/m:=h.room
  have f:=Nat.mod_add_div (b*x) m
  rw [e] at f
  have v: (b*y%m)+(b*x)=(b*x%m)+(b*y):=by
    have := Nat.mod_add_div (b*y) m
    omega
  rw [mul_sub]
  have z:(↑(b*y%m):ℤ)+b*x=(↑(b*x%m):ℤ)+b*y:=by exact_mod_cast v
  linear_combination z

theorem Near.scale_area (h:Near m b d x y) (g:Near m b d x z) :
    area (b*x%m) (b*y%m) (b*z%m) u v w=b*area x y z u v w:=by
  rw [area,h.diff,g.diff,area]
  ring

theorem Near.modulus (h:Near m b d x y) : (d:ℤ) ∣ (y:ℤ)-x :=
  Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.same)

theorem Near.unique (hm:0<m) (hb:0<b) (h:Near m b d x y) (stop:m≤b*d) : x=y:=by
  have e: (↑(b*x%m):ℤ)≡↑(b*y%m) [ZMOD (b*d:ℕ)] := by
    rw [Int.modEq_iff_dvd,h.diff,Nat.cast_mul]
    exact mul_dvd_mul_left _ h.modulus
  have f: b*x%m=b*y%m:=(Int.natCast_modEq_iff.mp e).eq_of_lt_of_lt
    ((Nat.mod_lt _ hm).trans_le stop) ((Nat.mod_lt _ hm).trans_le stop)
  have z:=h.diff
  rw [f,sub_self] at z
  exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left
    (by positivity:(b:ℤ)≠0))).symm

theorem exact_area (hm:0<m) (hb:0<b) (hd:0<d) (co:Nat.Coprime d m)
    (h:Near m b d x y) (g:Near m b d x z)
    (lu:0≤u) (lv:0≤v) (lw:0≤w)
    (hu:u≤(b:ℤ)*d) (hv:v≤(b:ℤ)*d) (hw:w≤(b:ℤ)*d)
    (pay:(m:ℤ)∣area x y z u v w) : area x y z u v w=0:=by
  have hi:0<(b:ℤ)*d:=by positivity
  have low: (d:ℤ)∣area x y z u v w :=
    dvd_sub (dvd_mul_of_dvd_left h.modulus _) (dvd_mul_of_dvd_right g.modulus _)
  have big:=area_small (Nat.mod_lt (b*x) hm) (Nat.mod_lt (b*y) hm) (Nat.mod_lt (b*z) hm)
    lu lv lw hu hv hw hi
  rw [h.scale_area g,mul_assoc] at big
  have dv:=mul_dvd_mul_left (b:ℤ) (co.isCoprime.mul_dvd low pay)
  have out: (b:ℤ)*area x y z u v w=0:= by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
    rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg
      (show 0≤(b:ℤ)*(d*m) by positivity)]
    exact big
  exact (mul_eq_zero.mp out).resolve_left (by positivity)

#print axioms Near.unique
#print axioms exact_area
end Torus.Refine
