import TorusFiveArborFibreContract
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem unique (H:Free p (m+k) n z) (R:(q:F)≠0) (X:x<p^m) (Y:y<p^m) (V:v<p^m)
    (N:x≠y) (M:x≠v) (A:Flat p m k d z x) (B:Flat p m k d z y) (C:Flat p m k d z v)
    (L:fits p m d q ((y:ℤ)-x) (z y-z x))
    (W:fits p m d q ((v:ℤ)-x) (z v-z x)):y=v:=by
  by_contra D
  have K:=contract (U:={x,y,v}) (d:=d) (x:=x) H R (by
    intro w J
    simp only [mem_insert,mem_singleton] at J
    rcases J with rfl|rfl|rfl <;> exact mem_range.mpr (by assumption)) (by
    intro w J
    simp only [mem_insert,mem_singleton] at J
    rcases J with rfl|rfl|rfl
    · simp [fits]
    · exact L
    exact W) (by
    intro w J
    simp only [mem_insert,mem_singleton] at J
    rcases J with rfl|rfl|rfl <;> assumption)
  simp [N,M,D] at K

end Torus.Pencil.Arbor.Depth.Fibre
