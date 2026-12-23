import TorusFiveArborSliceBoundRaw
namespace Torus.Pencil.Arbor.Depth.SliceBound
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.Density
variable {c t₀:ℤ}

theorem starts (H:Feasible p (a+1) n z) (L:Active (root p z)) (b:ℕ):
    DecidedBy p (a+1) (b+1) (b+2) z:=by
  intro x X y Y V
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,W,rfl⟩:=breakdown Y
  have E:(p:ℤ)∣(put l v:ℤ)-put i u:=(dvd_pow_self _ (Nat.succ_ne_zero b)).trans V
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at E
  simp only [Int.cast_natCast,put_cast] at E
  subst l
  have G:Lip p (child z i):=Lip.sub H.lip i
  have Q:=no_second H.lip H.free L i
  rw [dx,pow_succ'] at V
  rw [dy H.lip,cut_diff G Q U W,pow_succ',pow_succ' _ b]
  apply mul_dvd_mul_left
  apply mul_dvd_mul_left
  exact cut_lip G Q ((mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp V)

theorem active (O:2<p) (J:0<a) (H:Feasible p (a+1+b+1) n z)
    (L:Active (root p z)) (K:n≤heightIndex p (a+1)+2*b+3)
    (R:ρ≠0) (c:ℤ):
    (p+1)*#((range (p^(a+1+b+1))).filter fun x=>z x≡c+(p:ℤ)^(b+2)*ρ.val*x [ZMOD (p:ℤ)^(b+3)]) <
      2*p^(a+1+b+1):=by
  exact local_bound O J H (by omega) (starts H L (b+1)) R c

end Torus.Pencil.Arbor.Depth.SliceBound
