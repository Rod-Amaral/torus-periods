import TorusFiveArborSliceBoundLoad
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

theorem local_bound (O:2<p) (J:0<a) (H:Feasible p (a+1+b+1) n z)
    (K:n≤heightIndex p (a+1)+d+b+1)
    (V:DecidedBy p (a+1+b+1) (b+2) (d+1) z) (R:ρ≠0) (c:ℤ):
    (p+1)*#((range (p^(a+1+b+1))).filter fun x=>z x≡c+(p:ℤ)^d*ρ.val*x [ZMOD (p:ℤ)^(d+1)]) <
      2*p^(a+1+b+1):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by have:=H.high_odd O;omega)
  have D:=Density.strict O (estimate O J H (by omega) V R c)
  simpa only [groupSize,marked] using D

theorem limit (O:2<p) (J:0<a) (H:Feasible p (a+1+d+1) n z)
    (K:n≤heightIndex p (a+1)+2*(d+1)) (R:ρ≠0) (c:ℤ):
    (p+1)*#((range (p^(a+1+d+1))).filter fun x=>z x≡c+(p:ℤ)^(d+1)*ρ.val*x [ZMOD (p:ℤ)^(d+2)]) <
      2*p^(a+1+d+1):=by
  exact local_bound O J H (by omega) (fun _ _ _ _ W=>H.lip W) R c

end Torus.Pencil.Arbor.Depth.SliceBound
