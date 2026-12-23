import TorusFiveArborFibreExtra
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {g:ℕ→ℤ} {D:ℕ}

open Torus.Chain.Canopy.Last

theorem of_orders (Y:y<p^(m+k)) (Q:j<m) (E:Exact p j ((y:ℤ)-x))
    (W:Exact p (j+d) (z y-z x)):Contact p m k d z x:=by
  obtain ⟨u,T⟩:=E.1
  have K:(u:F)≠0:=by
    intro N
    apply E.2
    rw [T,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp N)
  have D:tint p (j+d) z y≠tint p (j+d) z x:=fun N=>W.2 (equal_tint W.1 N)
  exact ⟨y,Y,j,Q,E,_,div_ne_zero (sub_ne_zero.mpr D) K,tint_match W.1 T (div_mul_cancel₀ _ K).symm⟩

theorem of_color {f:ℕ→F} (T:Tint p (m+k) (j+d) z f)
    (X:x<p^m) (Y:y<p^(m+k)) (Q:j<m) (E:Exact p j ((y:ℤ)-x))
    (N:f x≠f y):Contact p m k d z x:=by
  have U:=X.trans_le (Nat.pow_le_pow_right (prime p).pos (Nat.le_add_right m k))
  exact of_orders Y Q E ⟨(Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ (j+d))) (T _ U _ Y)).dvd_iff.mpr (dvd_mul_right _ _),fun D=>N ((T.diff U Y).mpr D)⟩

theorem of_fit (Y:y<p^(m+k)) (Q:j<m) (E:Exact p j ((y:ℤ)-x))
    (R:(q:F)≠0) (L:fits p m d q ((y:ℤ)-x) (z y-z x)):Contact p m k d z x:=by
  refine ⟨y,Y,j,Q,E,q,R,?_⟩
  apply Int.ModEq.trans (Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.add_le_add_right Q d)) L)
  obtain ⟨u,T⟩:=E.1
  have J:(q:ℤ)≡(q:F).val [ZMOD (p:ℤ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff]
    simp
  rw [T,show j+1+d=d+j+1 by omega,pow_succ,pow_add]
  convert Int.ModEq.mul_left' (c:=(p:ℤ)^d*p^j) (J.mul_right u) using 1 <;> ring

end Torus.Pencil.Arbor.Depth.Fibre
