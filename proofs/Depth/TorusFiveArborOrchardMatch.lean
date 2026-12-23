import TorusFiveArborOrchardNear
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem match_canopy (E:Barren p D (t+1) (a+1) (n+1) z)
    (T:Tint p (a+2) (t+1) z f)
    (O:OpenLevels p (a+1) (t+1) D z f A) (L:t+1<D)
    (V:Near p (a+1) (f ∘ put l) B) (K:Canopy p A (a+1) (f ∘ put i)):B=A:=by
  by_cases W:l=i
  · subst l;exact V.many.unique K.many
  by_contra C
  have H:=E.good
  obtain ⟨y,Y,G⟩:=V.many.present
  have J:Beyond p (a+1) f i A:=⟨l,W,y,Y,fun D'=>C (G.symm.trans D')⟩
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr C) (sub_ne_zero.mpr W)
  apply ThinAt.reject (E.down i) (T.down H.lip i) K (O.step H T J) _ R (by omega) L
  constructor
  · intro x X U w Z V₁
    have Q:=(T.diff (put_lt i X) (put_lt i Z)).mp (U.trans V₁.symm)
    rw [dy H.lip,pow_succ'] at Q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp Q
  intro x X U
  have P:=T.count (i:=i) X U W
    (show B-A=r*(l-i) from (div_mul_cancel₀ _ (sub_ne_zero.mpr W)).symm)
  have M:mass p (a+1) (t+1) z i x r l≤cross (a+1) (t+1) r z i x:=
    single_le_sum (f:=mass p (a+1) (t+1) z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have Y₁:=load_any (d:=t+1) H.free (put_lt i X) R
  rw [load_step H.lip] at Y₁
  have D₁:=Nat.mul_le_mul_left (2*p) ((Nat.add_le_add_right (P.trans M) _).trans Y₁)
  rw [mul_add,mul_left_comm (2*p) p] at D₁
  unfold Near at V
  apply Nat.le_of_mul_le_mul_left _ (prime p).pos
  rw [←pow_succ']
  omega

theorem near_rows (odd:2<p) (H:Feasible p (a+t+3) n z)
    (Q:n≤heightIndex p (a+2)+2*(t+1))
    (T:Tint p (a+t+3) (t+1) z f)
    (V:Near p (a+t+2) (f ∘ put l) B) (K:Near p (a+t+2) (f ∘ put i) A):B=A:=by
  have E:Barren p (t+2) (t+1) (a+t+2) n z:=by
    apply no_pocket odd H (by omega)
    rw [show a+t+2-(t+1)+1=a+2 by omega]
    omega
  have h:=H.high_odd odd
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  exact match_canopy E T (by intro d L J;omega) (by omega) V (near_canopy odd K)
end Torus.Pencil.Arbor.Depth
