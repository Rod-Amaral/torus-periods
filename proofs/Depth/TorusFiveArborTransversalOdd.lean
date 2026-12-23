import TorusFiveArborTransversalShift
namespace Torus.Pencil.Arbor.Depth.Transversal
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
open Torus.Shear

theorem handshaking (e:ℕ→ℕ→ℕ)
    (S:∀x y:ℕ,e x y=e y x) (D:∀x:ℕ,e x x=0)
    (T:∀x∈U,∑y∈U,e x y=1) : 2∣U.card:=by
  let g (x y:ℕ):=if x<y then e x y else 0
  have K (x y:ℕ):e x y=g x y+g y x:=by
    rcases lt_trichotomy x y with L|L|L
    · simp [g,L,L.not_gt]
    · subst y;simp [g,D]
    simp [g,L,L.not_gt,S x y]
  have V:∑x∈U,∑y∈U,e x y=U.card:=by
    rw [sum_congr (s₂:=U) (g:=fun _=>1) rfl T];simp
  refine ⟨∑x∈U,∑y∈U,g x y,?_⟩
  rw [←V,two_mul]
  simp_rw [K,sum_add_distrib]
  exact congrArg (_+·) sum_comm

def AllEven (p m:ℕ) (U:Finset ℕ) (g:ℕ→ℤ):Prop:=
  ∀t:Fin (p^m),∀x:ℕ,∀c:ℤ,2∣((U.filter fun y=>g y-c≡(t.val:ℤ)*((y:ℤ)-x)
    [ZMOD (p^m:ℕ)])).card

omit [Fact p.Prime] in
theorem AllEven.total {g:ℕ→ℤ} (H:AllEven p m U g) (x:ℕ) (c:ℤ):
    2∣∑y∈U,hits (p^m) (g y-c) ((y:ℤ)-x):=by
  unfold Torus.Shear.hits
  rw [sum_comm]
  apply Finset.dvd_sum
  intro t _
  have K:=H t x c
  rw [card_filter] at K
  exact K

theorem impossible {g:ℕ→ℤ} (S:U⊆range (p^(a+1))) (X:x∈U)
    (P:2<p) (T:AllEven p (a+1) U g):False:=by
  have W:=T.total x (g x)
  rw [shift_total S X g] at W
  have K:=T.total x (g x+(p:ℤ)^a)
  simp_rw [←sub_sub] at K
  have M:2∣p^(a+1):=(Nat.dvd_add_right K).mp W
  have B:=(prime p).odd_of_ne_two (by omega)
  exact (B.pow).not_two_dvd_nat M
end Torus.Pencil.Arbor.Depth.Transversal
