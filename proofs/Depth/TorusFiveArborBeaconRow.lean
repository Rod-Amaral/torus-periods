import TorusFiveArborBeaconThree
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

theorem row_high (E:Barren 3 D t (a+t+1) n z)
    (T:Tint 3 (a+t+2) t z g₃) (K:t<D)
    (S:Solid 3 (a+t+1) (g₃ ∘ put L) V)
    (X:x<3^(a+t+2)) (N:V≠g₃ x) (O:OpenLevels 3 (a+t+1) t D z g₃ (g₃ x)):
    DeepAt 3 (t+1) (a+t+2) D z x:=by
  cases t with
  | zero=>
    have Z:=Nat.pow_pos (by decide:0<3) (n:=a+1)
    exact finish_levels (by decide) (E.good.raise_height (Nat.le_succ n)) T X
      (put_lt L Z) (fun W=>N ((S _ Z).symm.trans W.symm)) O
  | succ t=>
    have h:=E.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,u,U₁,rfl⟩:=breakdown X
    have li:L≠i:=by rintro rfl;exact N (S _ U₁).symm
    have Z:=ternary_outside T E.good li S N O K
    rw [at_child E.good.lip]
    exact Forced.high (by decide) (E.down i) (T.down E.good.lip i) U₁ Z

def ConstantRow (p m d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i:ZMod p):Prop:=
  ∀u<p^m,(p:ℤ)^d∣z (put i u)-z (put i 0)

theorem outside_high (H:Feasible 3 (a+t+2) n z)
    (Q:n≤heightIndex 3 (a+2)+2*t) (P:Prefix 3 (a+t+2) t z)
    (S:ConstantRow 3 (a+t+1) (t+1) z L)
    (X:x<3^(a+t+2)) (N:¬(3:ℤ)^(t+1)∣z x-z (put L 0)):
    DeepAt 3 (t+1) (a+t+2) (t+1) z x:=by
  have E:Barren 3 (t+1) t (a+t+1) n z:=by
    apply no_pocket (by decide) H (by omega)
    rw [show a+t+1-t+1=a+2 by omega]
    omega
  obtain ⟨f,T⟩:=P.tint
  have Z:=put_lt L (Nat.pow_pos (by decide:0<3) (n:=a+t+1))
  have C:Solid 3 (a+t+1) (f ∘ put L) (f (put L 0)):=by
    intro w W
    exact ((T.diff Z (put_lt L W)).mpr (S _ W)).symm
  exact row_high E T (by omega) C X (fun A'=>N ((T.diff Z X).mp A')) (by intro d J M;omega)

theorem different_count {R:Finset ℕ}
    (H:Feasible 3 (a+t+2) n z)
    (Q:n≤heightIndex 3 (a+2)+2*t) (P:Prefix 3 (a+t+2) t z)
    (S:ConstantRow 3 (a+t+1) (t+1) z L)
    (K:R⊆range (3^(t+1))) (M:∀x∈R,¬(3:ℤ)^(t+1)∣z x-z (put L 0)):
    R⊆eligible 3 t (a+t+2) z:=by
  intro u W
  exact mem_filter.mpr ⟨K W,outside_high H Q P S ((mem_range.mp (K W)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))) (M _ W)⟩
end Torus.Pencil.Arbor.Depth
