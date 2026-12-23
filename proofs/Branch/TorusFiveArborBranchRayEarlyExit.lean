import TorusFiveArborBranchRayEarlyLimit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Early
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
variable {P:Policy p} {V:ℕ→ℤ} {C:Policy 3}
open Torus.Pencil.Arbor.Depth.Tip

theorem row_live (O:2<p) (H:Feasible p (a+2) (a+2+(b+1)) z)
    (E:Account p (a+2) b k z P) (K:k≤p-1)
    (Q:¬Quiet p (a+2) z) (D₁:¬Active (root p z)) (I:ZMod p):
    ¬Quiet p (a+1) (child z I):=by
  intro T
  have U:Feasible p (a+1) (a+1+(b+1)) (child z I):=by
    rw [show a+2+(b+1)=a+1+(b+1)+1 by omega] at H
    exact H.restrict I
  obtain ⟨x,X,W⟩:=U.short1 O
  let J (s:ZMod p):=((0:ℕ),s)
  let S:Finset (ℕ×ZMod p):=(units p).image J
  have S₁:S⊆Allowed p (b+1):=by
    intro w M
    obtain ⟨r,R,rfl⟩:=mem_image.mp M
    exact allowed_iff.mpr ⟨Nat.succ_pos _,.inl (mem_units.mp R)⟩
  have A₁:=waste_add (i:=I) (x:=x) (a:=a+1) H.lip S₁ (by
    intro w M
    obtain ⟨r,R,rfl⟩:=mem_image.mp M
    exact gap_zero T (mem_units.mp R) _)
  have D₂:(p-1)*p^(a+1)≤∑w∈S,gap (a+1+1) w.1 w.2 z (put I x):=by
    have I₁:Function.Injective J:=fun _ _ W=>congrArg Prod.snd W
    unfold S
    rw [sum_image I₁.injOn]
    have M:(p-1)*p^(a+1)=∑_∈units p,p^(a+1):=by rw [sum_const,units_card,smul_eq_mul]
    rw [M]
    exact sum_le_sum (fun r R=>(H.exit_holes Q D₁ T r R x X).gap)
  have A₂:=(account_waste H.lip E (put_lt I X)).trans (Nat.mul_le_mul_right _ K)
  have P₁:0<p*p^a:=Nat.mul_pos (prime p).pos (Nat.pow_pos (prime p).pos)
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Early
