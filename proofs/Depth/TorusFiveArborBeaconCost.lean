import TorusFiveArborBeaconRow
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
variable {I J L U V W:ZMod 3} {g₃:ℕ→ZMod 3}
open Torus.Pencil.Fuse.Arbor

open Torus.Chain.Canopy
variable {R:Finset ℕ}
theorem exceptions_cost
    (H:Feasible 3 (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1)) (Y:2*(a+2)+c≤heightIndex 3 (a+2))
    (P:Prefix 3 (t+1+(a+1)) t z)
    (S:ConstantRow 3 (t+(a+1)) (t+1) z L)
    (K:R⊆range (3^(t+1))) (M:∀x∈R,¬(3:ℤ)^(t+1)∣z x-z (put L 0)):
    (2*t+5)*R.card≤2*(5+2*c)*3^(t+1):=by
  have E:R⊆eligible 3 t (t+1+(a+1)) z:=by
    rw [show t+1+(a+1)=a+t+2 by omega] at H P ⊢
    rw [show t+(a+1)=a+t+1 by omega] at S
    exact different_count H (by omega) P S K M
  obtain ⟨f,T⟩:=P.tint
  have X (u) (W:u∈R):u<3^(t+1+(a+1)):=
    (mem_range.mp (K W)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let C:=univ.erase (f (put L 0))
  have side (u) (W:u∈R):f u∈C:=by
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro N
    have Z:=put_lt L (Nat.pow_pos (by decide:0<3) (n:=t+(a+1)))
    rw [show t+(a+1)+1=t+1+(a+1) by omega] at Z
    exact M u W ((T.diff Z (X u W)).mp N.symm)
  have bound (u:ZMod 3): (2*t+5)*(R.filter (fun x=>f x=u)).card≤(5+2*c)*3^(t+1):=by
    let W:=R.filter (fun x=>f x=u)
    have J:W⊆R:=filter_subset _ _
    have G:Together 3 (t+1) z W:=by
      intro x A y B
      exact (T.diff (X _ (J A)) (X _ (J B))).mp
        ((mem_filter.mp A).2.trans (mem_filter.mp B).2.symm)
    have F₁:=tight (by decide) H Q (J.trans K)
      (fun _ A=>(mem_filter.mp (E (J A))).2) G le_rfl
    rwa [Nat.sub_self,pow_zero,one_mul,show 3+(t+1)*(3-1)=2*t+5 by omega,
      show 3+2+c*(3-1)=5+2*c by omega] at F₁
  have e:C.card=2:=by simp [C,card_erase_of_mem,ZMod.card]
  have T₁:=sum_le_sum (s:=C) (fun u _=>bound u)
  rwa [←mul_sum,←card_eq_sum_card_fiberwise side,sum_const,e,smul_eq_mul,←mul_assoc] at T₁

theorem ternary_exceptions
    (H:Feasible 3 (t+1+(a+1)) (2*(t+1+(a+1))+2) z)
    (Q:4≤a+1) (P:Prefix 3 (t+1+(a+1)) t z)
    (S:ConstantRow 3 (t+(a+1)) (t+1) z L)
    (K:R⊆range (3^(t+1))) (M:∀x∈R,¬(3:ℤ)^(t+1)∣z x-z (put L 0)):
    (2*t+5)*R.card≤18*3^(t+1):=
  exceptions_cost H (ternaryLower Q) (ternaryLower (by omega)) P S K M
end Torus.Pencil.Arbor.Depth
