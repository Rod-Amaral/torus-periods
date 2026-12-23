import TorusFiveArborFibrePrice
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

def Contact (p m k d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∃y<p^(m+k),∃j<m, Exact p j ((y:ℤ)-x) ∧
    ∃ρ:ZMod p,ρ≠0 ∧ matchAt p d j ρ ((y:ℤ)-x) (z y-z x)

omit [Fact p.Prime] in
theorem aligned (P:Flat p m k d z x) (Q:j<m) (U:u<p^k)
    (J:Exact p j ((y:ℤ)-x)) (L:matchAt p d j ρ ((y:ℤ)-x) (z y-z x)):
    Exact p j ((y:ℤ)-(x+p^m*u:ℕ)) ∧
      matchAt p d j ρ ((y:ℤ)-(x+p^m*u:ℕ)) (z y-z (x+p^m*u)):=by
  have B:((x+p^m*u:ℕ):ℤ)-x=(p:ℤ)^m*u:=by simp
  have X:(p:ℤ)^(j+1)∣((x+p^m*u:ℕ):ℤ)-x:=by
    rw [B]
    exact (pow_dvd_pow _ Q).trans (dvd_mul_right _ _)
  constructor
  · rw [←sub_sub_sub_cancel_right _ _ (x:ℤ)]
    refine ⟨dvd_sub J.1 ((pow_dvd_pow _ (Nat.le_succ j)).trans X),fun W=>J.2 ?_⟩
    simpa using dvd_add W X
  have V:matchAt p d j ρ (((x+p^m*u:ℕ):ℤ)-x) (z (x+p^m*u)-z x):=by
    rw [matchAt,Int.modEq_iff_dvd]
    apply dvd_sub _ ((pow_dvd_pow _ (Nat.add_le_add_right Q d)).trans (P u U))
    rw [pow_add,mul_assoc,mul_comm ((p:ℤ)^d)]
    exact mul_dvd_mul_right (dvd_mul_of_dvd_right X _) _
  simpa only [matchAt,←mul_sub,sub_sub_sub_cancel_right] using
    (Int.ModEq.sub L V)

theorem room (H:Free p (m+(a+1)) n z)
    (E:∀u v:ℕ,z (x+p^m*v)-z (x+p^m*u)=(p:ℤ)^m*(g v-g u))
    (X:x<p^m) (P:Flat p m (a+1) d z x) (C:Contact p m (a+1) d z x):
    Room p a d g:=by
  obtain ⟨y,Y,j,Q,J,r,R,L⟩:=C
  refine ⟨r,R,?_⟩
  intro u U
  have N:¬(p:ℤ)^m∣(y:ℤ)-x:=fun D=>J.2 ((pow_dvd_pow _ Q).trans D)
  refine room_at H E X U Y N R ?_
  obtain ⟨D,M⟩:=aligned P Q U J L
  rw [wt_exact _ _ (by omega:j<m+(a+1)) D,ite_eq_left M]
  exact Nat.pow_pos (prime p).pos

end Torus.Pencil.Arbor.Depth.Fibre
