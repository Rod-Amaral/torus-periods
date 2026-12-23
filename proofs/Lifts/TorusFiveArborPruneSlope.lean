import TorusFiveArborStretchExample
import TorusFiveArborOffset729
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

theorem heavy (E:Far p a e A B C W)
    (L:Line (p^a) (p^(a+d)) A B C)
    (Z:Fixed p a (a+d+1) e A B):¬Gap p a d A B ∧ ¬Gap p a d A C:=by
  have K:(p:ℤ)^(e+d+1)∣B.2-A.2:=by
    rw [Fixed,show a+d+1+e=a+(e+d+1) by omega,pow_add _ a] at Z
    exact (Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))).mp Z
  constructor
  · rintro ⟨j,J,R,N⟩
    have B₀:j≤e:=le_of_not_gt fun Q=>E.2.1.2 ((pow_dvd_pow _ Q).trans R)
    exact N ((pow_dvd_pow _ (by omega:j+d+1≤e+d+1)).trans K)
  rintro ⟨j,J,R,N⟩
  have F:Fixed p a (a+d) e A B:=(pow_dvd_pow _ (by omega:a+d+e≤a+d+1+e)).trans Z
  have P:=(E.required L le_rfl F).of_dvd (pow_dvd_pow _ (by omega:j+d+1≤a+d))
  apply N
  apply P.dvd_iff.mpr
  have U:=(E.2.2.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp R
  apply remove E.2.1
  rw [mul_right_comm,show j+d+1+e=j+(e+d+1) by omega,pow_add _ j]
  exact mul_dvd_mul U K

variable [Fintype κ]

theorem cover (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f)) (I:Constant r s f)
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Z:Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (L:Line (p^a) (p^(a+d)) (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (P:¬(p:ℤ)^a∣(f j (σ j)).1-(f i (σ i)).1)
    (M:p^k<(copies p a d (f i (σ i)) (f i)).card+(copies p a d (f j (σ j)) (f j)).card)
    (N:p^k<(copies p a d (f i (σ i)) (f i)).card+(copies p a d (f l (σ l)) (f l)).card)
    (O:p^k<(copies p a d (f j (σ j)) (f j)).card+(copies p a d (f l (σ l)) (f l)).card):
    ¬Gap p a d (f i (σ i)) (f j (σ j)) ∧ ¬Gap p a d (f i (σ i)) (f l (σ l)):=by
  rcases farOr p a (f i (σ i)) (f j (σ j)) (f l (σ l)) with ⟨e,W,E⟩|⟨e,W,E⟩|⟨U,V⟩
  · exact heavy E L (live co H I ij il jl Z L E N O)
  · exact (heavy E (swap L) (live co H I il ij jl.symm (swap Z) (swap L) E
      M (by rwa [Nat.add_comm _ (copies p a d (f j (σ j)) (f j)).card]))).symm
  · exact (P U).elim

end Torus.Compression.Repair.Prune
