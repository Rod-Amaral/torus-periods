import Mathlib.Data.Nat.Choose.Dvd
import TorusFiveArborMeanConvolve
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

variable {L Q:Form p}

theorem vanish (A:Data A₀ L r u₁) (B:Data B₀ Q s v₁) (U:j₁∈range (n+1))
    (V:j₁<r ∨ n<j₁+s):moment L j₁*moment Q (n-j₁)*n.choose j₁=0:=by
  rcases V with E|E
  · rw [A.small _ E,zero_mul,zero_mul]
  have :=mem_range.mp U
  rw [B.small _ (by omega),mul_zero,zero_mul]

theorem smaller (A:Data A₀ L r u₁) (B:Data B₀ Q s v₁) (U:n<r+s):moment (conv L Q) n=0:=by
  rw [conv_power]
  exact sum_eq_zero fun _ I=>vanish A B I (by omega)

theorem leading (A:Data A₀ L r u₁) (B:Data B₀ Q s v₁):
    moment (conv L Q) (r+s)=moment L r*moment Q s*(r+s).choose r:=by
  rw [conv_power,sum_eq_single_of_mem r (mem_range.mpr (by omega)),Nat.add_sub_cancel_left]
  exact fun _ I K=>vanish A B I (by omega)

theorem extra (A:Data A₀ L r u₁) (B:Data B₀ Q s v₁):
    moment (conv L Q) (r+s+1)=
      moment L r*moment Q (s+1)*(r+s+1).choose r+
      moment L (r+1)*moment Q s*(r+s+1).choose (r+1):=by
  have E:({r,r+1}:Finset ℕ)⊆range (r+s+1+1):=by
    intro i I
    simp only [mem_insert,mem_singleton] at I
    exact mem_range.mpr (by omega)
  rw [conv_power,←sum_subset E,sum_pair (by omega:r≠r+1),
    show r+s+1-r=s+1 by omega,show r+s+1-(r+1)=s by omega]
  intro i I N
  simp only [mem_insert,mem_singleton] at N
  exact vanish A B I (by omega)

theorem joined (A:Data A₀ L r u₁) (B:Data B₀ Q s v₁) (K:r+s<p):
    Data (A₀+B₀) (conv L Q) (r+s) (u₁+v₁):=by
  refine ⟨conv_loc A.loc B.loc,fun _ U=>smaller A B U,?_,?_⟩
  · have Z:(((r+s).choose r:ℕ):ZMod p)≠0:=by
      intro G
      have N:=(prime p).coprime_choose_of_lt K (Nat.le_add_right r s)
      exact (prime p).not_dvd_one (N.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) ((ZMod.natCast_eq_zero_iff _ _).mp G))
    rw [leading A B]
    exact mul_ne_zero (mul_ne_zero A.first B.first) Z
  have V:((r+s+1).choose r:ZMod p)*(↑(s+1:ℕ))=(↑(r+s+1:ℕ):ZMod p)*↑((r+s).choose r):=by
    have H:=Nat.choose_mul_succ_eq (r+s) r
    rw [show r+s+1-r=s+1 by omega,mul_comm _ (r+s+1)] at H
    rw [←Nat.cast_mul,←Nat.cast_mul,H]
  have W:((r+s+1).choose (r+1):ZMod p)*(↑(r+1:ℕ))=(↑(r+s+1:ℕ):ZMod p)*↑((r+s).choose r):=by
    rw [←Nat.cast_mul,←Nat.cast_mul,Nat.add_one_mul_choose_eq]
  rw [extra A B,A.second,B.second,leading A B]
  linear_combination moment L r * moment Q s * v₁ * V + moment L r * moment Q s * u₁ * W

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
