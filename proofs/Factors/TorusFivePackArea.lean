import TorusFivePackSame
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

def area (r s w:ℕ) (u v q:ℤ) := ((s:ℤ)-r)*(q-u)-(v-u)*(w-r)

variable {u v q M:ℤ}

theorem area_sorted (hr:r<p) (hs:s<p) (hw:w<p)
    (lo:0≤u) (uv:u≤v) (vq:v≤q) (hi:q≤M) (pos:0<M) :
    |area r s w u v q| < M*p := by
  have one : |(s:ℤ)-w|≤(p:ℤ)-1 := abs_le.mpr (by omega)
  have two : |(s:ℤ)-r|≤(p:ℤ)-1 := abs_le.mpr (by omega)
  rw [show area r s w u v q=(v-u)*(s-(w:ℤ))+(q-v)*(s-(r:ℤ)) by unfold area;ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr uv),abs_of_nonneg (sub_nonneg.mpr vq)]
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left one (sub_nonneg.mpr uv))
    (mul_le_mul_of_nonneg_left two (sub_nonneg.mpr vq)))
  have diff : q-u≤M := by omega
  have b := mul_le_mul_of_nonneg_right diff (show 0≤(p:ℤ)-1 by omega)
  linarith

theorem area_low (hr:r<p) (hs:s<p) (hw:w<p) (lo:0≤u)
    (uv:u≤v) (uq:u≤q) (hv:v≤M) (hq:q≤M) (pos:0<M) :
    |area r s w u v q| < M*p := by
  rcases le_total v q with g|g
  · exact area_sorted hr hs hw lo uv g hq pos
  rw [show area r s w u v q= -area r w s u q v by unfold area;ring,abs_neg]
  exact area_sorted hr hw hs lo uq g hv pos

theorem area_small (hr:r<p) (hs:s<p) (hw:w<p) (lu:0≤u) (lv:0≤v) (lq:0≤q)
    (hu:u≤M) (hv:v≤M) (hq:q≤M) (pos:0<M) :
    |area r s w u v q| < M*p := by
  rcases (show (u≤v ∧ u≤q) ∨ (v≤u ∧ v≤q) ∨ (q≤u ∧ q≤v) by omega) with a|a|a
  · exact area_low hr hs hw lu a.1 a.2 hv hq pos
  · rw [show area r s w u v q=area s w r v q u by unfold area;ring]
    exact area_low hs hw hr lv a.2 a.1 hq hu pos
  rw [show area r s w u v q=area w r s q u v by unfold area;ring]
  exact area_low hw hr hs lq a.1 a.2 hu hv pos

theorem area_zero (odd:Nat.Coprime 2 p)
    (hr:r<p) (hs:s<p) (hw:w<p) (lu:0≤u) (lv:0≤v) (lq:0≤q)
    (hu:u≤(2:ℤ)^k) (hv:v≤(2:ℤ)^k) (hq:q≤(2:ℤ)^k)
    (i:(2:ℤ)^k∣(s:ℤ)-r) (j:(2:ℤ)^k∣(w:ℤ)-r)
    (d:(p:ℤ)∣area r s w u v q) : area r s w u v q=0 := by
  have co : IsCoprime ((2:ℤ)^k) (p:ℤ) := by
    simpa using (odd.pow_left k).isCoprime
  have both := co.mul_dvd (show (2:ℤ)^k∣area r s w u v q from
    dvd_sub (dvd_mul_of_dvd_left i _) (dvd_mul_of_dvd_right j _)) d
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs both
  rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by positivity : 0≤(2:ℤ)^k*p)]
  exact area_small hr hs hw lu lv lq hu hv hq (by positivity)

#print axioms area_zero
end Torus.Interleave
