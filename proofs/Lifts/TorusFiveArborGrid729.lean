import TorusFiveArborGridOmit
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

open Torus.Compression.SectionLine Torus.Compression.SquareNine
variable {g:ℕ→ℤ} {q:ℕ} {ι:Type} {G:ι→Point}

theorem varies_in (H:Feasible 3 (a+(m+2)) (b+1+(m+2)) z) (X:x<3^a) (Y:ℤ):
    ∃u<(3^(m+2):ℕ),¬z (x+3^a*u)≡Y [ZMOD (3:ℤ)^b]:=by
  let f:=fun i:Fin (3^(a+(m+2)))=>pt 3 z i.val
  have E:Cap (3^a*3^(m+2)) (3^(b+1)*3^(m+2)) f:=by
    rw [←pow_add,←pow_add]
    intro i j k ij ik jk
    exact H.free _ i.isLt _ j.isLt _ k.isLt (fun Z=>ij (Fin.ext Z))
      (fun Z=>ik (Fin.ext Z)) (fun Z=>jk (Fin.ext Z))
  obtain ⟨u,U,T⟩:=in_section (m:=m) (by positivity) (by positivity) E (x:ℤ) (3*Y)
  refine ⟨u,U,fun B=>?_⟩
  have V:x+3^a*u<3^(a+(m+2)):=by rw [add_comm a];exact spread_in X U
  apply T ⟨_,V⟩
  · simp [f,pt]
  rw [Int.natCast_pow,Nat.cast_ofNat,pow_succ']
  exact B.mul_left'

theorem varies729 (H:Feasible 3 6 14 z):
    (∀x<27,∀Y:ℤ,∃u<(27:ℕ),¬z (x+27*u)≡Y [ZMOD (3:ℤ)^10]) ∧
    (∀x<9,∀Y:ℤ,∃u<(81:ℕ),¬z (x+9*u)≡Y [ZMOD (3:ℤ)^9]) ∧
    (∀x<3,∀Y:ℤ,∃u<(243:ℕ),¬z (x+3*u)≡Y [ZMOD (3:ℤ)^8]) ∧
    ¬Prefix 3 6 7 z:=
  ⟨fun _ X=>varies_in (a:=3) (m:=1) (b:=10) H X,fun _ X=>varies_in (a:=2) (m:=2) (b:=9) H X,
    fun _ X=>varies_in (a:=1) (m:=3) (b:=8) H X,no_seven H⟩

end Grid

end Three

end Last

end Torus.Chain.Canopy
