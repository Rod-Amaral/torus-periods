import TorusFiveArborSectorEdge
namespace Torus.Pencil.Arbor.Depth.Sector
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}

variable {ρ:ZMod p} {w:ℕ}

theorem projection (G:Free p m n z) (W:w<p^m)
    (E:Exact p 0 ((x:ℤ)-w)) (R:ρ≠0)
    (H:matchAt p d 0 ρ ((x:ℤ)-w) (z x-z w)) (J:j<m)
    (Q:0<j) (S:U⊆range (p^m))
    (V:∀y∈U,(p:ℤ)^j∣(y:ℤ)-x ∧ matchAt p d j ρ ((y:ℤ)-x) (z y-z x)):
    U.card≤p^(m-(j+1)):=by
  obtain ⟨t,_,_,T⟩:=extend E H (Nat.zero_lt_of_lt J)
  have L (y:ℕ) (Y:y∈U):∃u:ℕ,u<p^m ∧ (u:ZMod p)=ρ ∧ partner p m d u z w y ∧
        fits p (j+1) d u ((x:ℤ)-w) (z x-z w):=
    exterior E H J Q (V y Y).1 (V y Y).2
  choose! g K using L
  rw [←Torus.Tree.residue_size (p:=p) J t]
  apply card_le_card_of_injOn g
  · intro y Y
    exact mem_filter.mpr ⟨mem_range.mpr (K y Y).1,precise E (shorten T J) (K y Y).2.2.2⟩
  intro y Y v V₁ B
  have P:=Torus.Pencil.unique (d:=d) (t:=g y) G W
    (by rw [(K y Y).2.1];exact R)
  rw [←card_filter] at P
  apply card_le_one.mp P
  · exact mem_filter.mpr ⟨S Y,(K y Y).2.2.1⟩
  · rw [B]
    exact mem_filter.mpr ⟨S V₁,(K v V₁).2.2.1⟩
end Torus.Pencil.Arbor.Depth.Sector
