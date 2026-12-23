import TorusFiveArborReserveTipHeavy
namespace Torus.Pencil.Arbor.Depth.BranchRay.Early
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
variable {P:Policy p} {V:ℕ→ℤ} {C:Policy 3}
open Torus.Pencil.Arbor.Depth.Tip

theorem account_waste (L:Lip p z) (E:Account p (a+1) b k z P) (X:x<p^(a+1)):
    waste p (a+1) b z x≤k*p^a:=by
  have K:(a+1)*(p-1)*p^a+waste p (a+1) b z x ≤ ((a+1)*(p-1)+k)*p^a:=by
    apply le_trans (Nat.add_le_add_right (atom_total L a b x) _)
    rw [waste,←sum_add_distrib]
    apply le_trans _ (E.total X)
    apply sum_le_sum
    rintro ⟨d,r⟩ W
    have H:gap (a+1) d r z x≤P x d r-load (a+1) d r z x:=by
      apply gap_le
      intro y Y Q
      have :=(E.valid Y W).1
      rw [←E.local_eq Q] at this
      omega
    dsimp only
    have :=(E.valid X W).1
    omega
  rw [add_mul _ k] at K
  exact Nat.le_of_add_le_add_left K

theorem limit (L:Lip p z) (E:Account p (a+1) b k z P) (J:Shortfall p a b s z):
    s≤p*k:=by
  obtain ⟨x,X,W⟩:=J
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (prime p).pos (n:=a))
  rw [mul_assoc]
  exact W.trans (Nat.mul_le_mul_left p (account_waste L E X))

theorem initial_prefix (O:2<p) (H:Feasible p (a+2) (a+2+(b+1)) z)
    (E:Account p (a+2) b 2 z P):Prefix p (a+2) a z:=by
  apply Shortfall.prefix (b:=b) O H
  intro W
  have :=limit H.lip E W
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Early
