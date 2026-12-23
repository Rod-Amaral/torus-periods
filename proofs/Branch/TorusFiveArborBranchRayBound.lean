import TorusFiveArborBranchRayLift
namespace Torus.Pencil.Arbor.Depth.BranchRay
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
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}

def Bound (p m d q s:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop:=
  ∀j:ℕ,j+s≤m→∀U:Finset ℕ,U⊆range (p^m)→
    (∀y∈U,(p:ℤ)^j∣(y:ℤ)-x ∧ fits p (j+s) d q ((y:ℤ)-x) (z y-z x))→
    U.card≤p^(m-(j+s))

theorem exterior_bound (G:Free p m n z) (W:w<p^m)
    (E:Exact p 0 ((x:ℤ)-w)) (R:(q:ZMod p)≠0)
    (H:fits p m d q ((x:ℤ)-w) (z x-z w)) (J:j+s≤m)
    (Q:0<j) (N:0<s) (S:U⊆range (p^m))
    (V:∀y∈U,(p:ℤ)^j∣(y:ℤ)-x ∧ fits p (j+s) d q ((y:ℤ)-x) (z y-z x)):
    U.card≤p^(m-(j+s)):=by
  have L (y:ℕ) (Y:y∈U):∃u:ℕ,u<p^m ∧ (u:ZMod p)=q ∧ partner p m d u z w y ∧
        fits p (j+s) d u ((x:ℤ)-w) (z x-z w):=
    at_anchor E H J Q N (V y Y).1 (V y Y).2
  choose! g K using L
  rw [←Torus.Tree.residue_size (p:=p) J q]
  apply card_le_card_of_injOn g
  · intro y Y
    exact mem_filter.mpr ⟨mem_range.mpr (K y Y).1,precise E (trim H J) (K y Y).2.2.2⟩
  intro y Y v V₁ B
  have P:=Torus.Pencil.unique (d:=d) (t:=g y) G W
    (by rw [(K y Y).2.1];exact R)
  rw [←card_filter] at P
  apply card_le_one.mp P
  · exact mem_filter.mpr ⟨S Y,(K y Y).2.2.1⟩
  · rw [B]
    exact mem_filter.mpr ⟨S V₁,(K v V₁).2.2.1⟩

variable {I:ZMod p}

theorem Bound.step (H:Lip p z) (K:∀j:ℕ,j+s≤m+1→0<j→∀U:Finset ℕ,U⊆range (p^(m+1))→
    (∀y∈U,(p:ℤ)^j∣(y:ℤ)-put I x ∧ fits p (j+s) d q ((y:ℤ)-put I x)
      (z y-z (put I x)))→U.card≤p^(m+1-(j+s))):
    Bound p m d q s (child z I) x:=by
  intro j J U S V
  rw [←card_image_of_injective U (put_injective I),show m-(j+s)=m+1-(j+1+s) by omega]
  apply K (j+1) (by omega) (by omega)
  · intro w E
    obtain ⟨y,Y,rfl⟩:=mem_image.mp E
    exact mem_range.mpr (put_lt _ (mem_range.mp (S Y)))
  intro w E
  obtain ⟨y,Y,rfl⟩:=mem_image.mp E
  rw [dx,dy H,pow_succ']
  refine ⟨mul_dvd_mul_left _ (V y Y).1,?_⟩
  rw [fits,show j+1+s+d=j+s+d+1 by omega,pow_succ' _ (j+s+d),
      mul_left_comm ((p:ℤ)^d*q) p ((y:ℤ)-x)]
  exact Int.ModEq.mul_left' (V y Y).2

theorem Bound.down (H:Lip p z) (K:Bound p (m+1) d q s z (put I x)):
    Bound p m d q s (child z I) x:=
  Bound.step H fun j J _=>K j J
end Torus.Pencil.Arbor.Depth.BranchRay
