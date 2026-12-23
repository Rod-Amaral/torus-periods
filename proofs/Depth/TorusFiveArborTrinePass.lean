import TorusFiveArborTrineLinear
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

theorem Slim.pass (H:Slim (m+1) d q z f A r) (L:Lip 3 z)
    (I₁:3*q<groupSize 3 (m+1) (f ∘ put i) A) (L₁:l≠i)
    (K₁:2*q<groupSize 3 (m+1) (f ∘ put l) A)
    (M:∀k:F,q<groupSize 3 (m+1) (f ∘ put k) A) (j:F):
    Slim m d (q/3) (child z j) (f ∘ put j) A r:=by
  obtain ⟨x₀,X₀⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) I₁)
  obtain ⟨V₀,C₀⟩:=mem_filter.mp X₀
  let base:=put i x₀
  let w (x:ℕ):=(z x-z base)/((3:ℕ):ℤ)^d
  have rep (x:ℕ) (hx:x<3^(m+2)) (e:f x=A):((3:ℕ):ℤ)^d*w x=z x-z base:=
    Int.mul_ediv_cancel' (H.agree _ (put_lt i (mem_range.mp V₀)) C₀ x hx e)
  let g (l:F) (x:ℕ):=(w (put l x):F)-r*l
  have W:Apart (weight (m+1) f A g) q:=by
    apply H.apart L g
    intro s l _ x hx y hy cx cy eq
    have rel : z (put l y)-z (put s x)=((3:ℕ):ℤ)^d*(w (put l y)-w (put s x)) := by
      rw [mul_sub,rep _ (put_lt l hy) cy,rep _ (put_lt s hx) cx]; ring
    rw [matchAt,rel,mul_assoc,show 0+1+d=d+1 by omega,pow_succ]
    have ne := pow_ne_zero d (by decide:((3:ℕ):ℤ)≠0)
    rw [show ∀ v w:ℤ, ((3:ℕ):ℤ)^d*v ≡ ((3:ℕ):ℤ)^d*w [ZMOD ((3:ℕ):ℤ)^d*((3:ℕ):ℤ)] ↔ v ≡ w [ZMOD ((3:ℕ):ℤ)] from
      fun _ _ => ⟨Int.ModEq.mul_left_cancel' ne,fun h => h.mul_left'⟩,
      ←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
    unfold g at eq
    linear_combination eq
  have fixed:=private_all W (weight_sum (m+1) f A g) I₁ L₁ K₁ M
  constructor
  · intro x hx cx y hy cy
    have P:=W.fixed fixed (weight_here g hx (i:=j) cx) (weight_here g hy (i:=j) cy)
    have eq:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp (sub_left_inj.mp P)
    obtain ⟨c,hc⟩:=Int.modEq_iff_dvd.mp eq
    refine ⟨c,?_⟩
    apply mul_left_cancel₀ (by decide:((3:ℕ):ℤ)≠0)
    rw [←dy L]
    linear_combination rep _ (put_lt j hx) cx - rep _ (put_lt j hy) cy + ((3:ℕ):ℤ)^d*hc
  intro x X I
  have G:=H.bound _ (put_lt j X) I
  rw [load_step L] at G
  omega
end Torus.Pencil.Arbor.Depth.Trine
