import TorusFiveArborSliceBoundActive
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

def hits (p a d:ℕ) (z:ℕ→ℤ) (ρ:ZMod p) (c:ℤ):ℕ:=
  #((range (p^a)).filter fun x=>z x≡c+(p:ℤ)^d*ρ.val*x [ZMOD (p:ℤ)^(d+1)])

theorem low (O:2<p) (H:Feasible p m (2*m+1) z) (D:0<d) (V:d+2≤m)
    (R:ρ≠0) (c:ℤ):(p+1)*hits p m d z ρ c<2*p^m:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero D.ne'
  obtain ⟨a,J,rfl⟩:∃a:ℕ,0<a ∧ m=a+1+d+1:=⟨m-d-2,by omega,by omega⟩
  apply SliceBound.limit O J H _ R c
  have:=odd_index (show 1<a+1 by omega) O
  omega

theorem upper (O:2<p) (H:Feasible p m (2*m+2) z)
    (L:Active (root p z)) (D:2≤d) (V:d<m)
    (R:ρ≠0) (c:ℤ):(p+1)*hits p m d z ρ c<2*p^m:=by
  obtain ⟨b,rfl⟩:∃b:ℕ,d=b+2:=⟨d-2,by omega⟩
  obtain ⟨a,J,rfl⟩:∃a:ℕ,0<a ∧ m=a+1+b+1:=⟨m-b-2,by omega,by omega⟩
  apply active O J H L _ R c
  have:=odd_index (show 1<a+1 by omega) O
  omega

end Torus.Pencil.Arbor.Depth.SliceBound
