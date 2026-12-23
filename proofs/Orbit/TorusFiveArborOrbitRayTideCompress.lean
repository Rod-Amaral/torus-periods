import TorusFiveArborOrbitRayTideHits
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


variable {V:Finset (Pt q)}

omit [Fact q.Prime] in
theorem large_size (D:16≤d) (M:q≤d*n) (B:d^6≤q):32*d^2≤n:=by
  apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
  apply le_trans _ (B.trans M)
  have :=Nat.pow_le_pow_left D 3
  nlinarith only [Nat.mul_le_mul_right (d^3) (show 32≤d^3 by omega)]

theorem dislikes (D:16≤d) (B:d^6≤q) (M:q≤d*V.card) (H:(hits V g).card≤2):
    4*(d:ℤ)*corr (center V) g≤ -norm (center V):=by
  have E:8*d≤V.card:=(show 8*d≤32*d^2 by nlinarith).trans (large_size D M B)
  have P:0<q:=(Fact.out:q.Prime).pos
  have J:(size q)≤2*(d:ℤ)*V.card:=by
    unfold size
    exact_mod_cast (show q+1≤2*d*V.card by nlinarith)
  have L:4*size q≤(V.card:ℤ)^2:=by
    have Q:(8:ℤ)*d≤V.card:=by exact_mod_cast E
    nlinarith only [J,mul_le_mul_of_nonneg_right Q (show (0:ℤ)≤V.card by positivity)]
  have C:(0:ℤ)≤size q:=by unfold size;positivity
  have A:2*corr (center V) g≤ -size q*(V.card:ℤ)^2:=by
    rw [corr_eq]
    have R:((hits V g).card:ℤ)≤2:=by exact_mod_cast H
    nlinarith only [mul_le_mul_of_nonneg_left R (sq_nonneg (size q)),
      mul_le_mul_of_nonneg_left L C]
  rw [norm_center]
  nlinarith only [mul_le_mul_of_nonneg_left A (show (0:ℤ)≤2*d by positivity),
    mul_le_mul_of_nonneg_right J (show (0:ℤ)≤size q*V.card by positivity),
    mul_nonneg C (sq_nonneg (V.card:ℤ))]

theorem compressed (D:16≤d) (B:d^6≤q) (M:q≤d*V.card) (C:V.card≤q)
    (R:q≤d*S.card) (H:thin S) (L:∀g∈S,(hits V g).card≤2):
    S.card^6≤d^18*energy (derived S):=by
  have P:0<q:=(Fact.out:q.Prime).pos
  have E:0<V.card:=Nat.pos_of_mul_pos_left (lt_of_lt_of_le P M)
  have A:0<norm (center V):=by
    rw [norm_center]
    exact mul_pos (mul_pos (by unfold size;positivity) (by exact_mod_cast E))
      (by unfold size;omega)
  exact H.energy_bound A (center_zero V) D R (large_size D R B)
    (fun g I=>dislikes D B M (L g I))

end
end Torus.Duplex.Ridge.Tide
